module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Smooth Modulation Decomposition and Weak-Interaction Coupling

Given a state Banach space $E$, a modulation parameter Banach space $P$, an orthogonality target
Banach space $F$, a differentiable profile family $\Phi : P \to E$, and a family of continuous
linear orthogonality functionals $\Lambda : P \to (E \to_L F)$, the nonlinear modulation
orthogonality map $(u, p) \mapsto \Lambda(p)(u - \Phi(p))$ vanishes along the profile manifold
$(\Phi(p), p)$. Linearizing at $(\Phi(p_0), p_0)$ yields the coupling operator
$M = \Lambda(p_0) \circ \Phi' : P \to_L F$. Whenever $M$ is invertible as a continuous linear
equivalence, the implicit function theorem produces a local modulation parameter map
$u \mapsto p(u)$ and residual map $u \mapsto \varepsilon(u) = u - \Phi(p(u))$ near $\Phi(p_0)$
satisfying exact nonlinear orthogonality $\Lambda(p(u))(\varepsilon(u)) = 0$, uniqueness,
Fréchet derivative formulas via the oblique residual projection
$I_E - \Phi' \circ M^{-1} \circ \Lambda(p_0)$, neighborhood preservation of $C^n$ regularity for
every $n : \mathbb{N}_\infty^\omega$ (including $n = \infty$), and linear Lipschitz bounds in a
neighborhood of $\Phi(p_0)$. In weak-interaction multi-soliton regimes where $M$ is a small
operator-norm perturbation of a diagonal ContinuousLinearEquiv $D$, a Neumann-series criterion
guarantees invertibility of $M$.

## Main definitions

- `PaperLib.ContinuousLinearMap.modulationOrthogonalityMap`: the nonlinear modulation
  orthogonality map `q ↦ Λ q.2 (q.1 - Φ q.2)` on `E × P`.
- `PaperLib.ContinuousLinearMap.modulationCouplingOp`: the linearized modulation coupling operator
  `Λ₀.comp Φ' : P →L[ℝ] F`.
- `PaperLib.ContinuousLinearMap.modulationResidualProj`: the oblique residual projection operator
  `id - Φ'.comp (Minv.comp Λ₀) : E →L[ℝ] E`.
- `PaperLib.HasStrictFDerivAt.modulationParam`,
  `PaperLib.HasStrictFDerivAt.modulationResidual`: local implicit modulation parameter map
  `E → P` and residual map `E → E` around `Φ p₀`.
- `PaperLib.ContinuousLinearMap.euclideanFirstAxisDeriv`: continuous linear tangent map
  `t ↦ (t, 0)` of the first-coordinate profile curve in `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PaperLib.ContinuousLinearMap.comp_modulationResidualProj_eq_zero`,
  `PaperLib.ContinuousLinearMap.modulationResidualProj_comp_eq_zero`,
  `PaperLib.ContinuousLinearMap.modulationResidualProj_idem`,
  `PaperLib.ContinuousLinearMap.range_modulationResidualProj_eq_ker`,
  `PaperLib.ContinuousLinearMap.ker_modulationResidualProj_eq_range`: algebraic projection, range,
  and kernel identities for `PaperLib.ContinuousLinearMap.modulationResidualProj`.
- `PaperLib.ContinuousLinearMap.isInvertible_of_norm_comp_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.isInvertible_of_norm_mul_norm_sub_lt_one`: Neumann-series
  invertibility criteria for weak-interaction perturbations of a reference equivalence
  `D : P ≃L[ℝ] F`.
- `PaperLib.HasStrictFDerivAt.hasStrictFDerivAt_modulationOrthogonalityMap`,
  `PaperLib.HasStrictFDerivAt.isInvertible_partial_modulationOrthogonalityMap`: strict Fréchet
  derivative and partial invertibility of
  `PaperLib.ContinuousLinearMap.modulationOrthogonalityMap` at `(Φ p₀, p₀)`.
- `PaperLib.HasStrictFDerivAt.modulationParam_self`,
  `PaperLib.HasStrictFDerivAt.modulationResidual_self`,
  `PaperLib.HasStrictFDerivAt.eventually_orthogonality_modulationResidual`,
  `PaperLib.HasStrictFDerivAt.eventually_modulationOrthogonalityMap_eq_zero_iff`,
  `PaperLib.HasStrictFDerivAt.hasStrictFDerivAt_modulationParam`,
  `PaperLib.HasStrictFDerivAt.hasStrictFDerivAt_modulationResidual`,
  `PaperLib.HasStrictFDerivAt.contDiffAt_modulationParam`,
  `PaperLib.HasStrictFDerivAt.contDiffAt_modulationResidual`,
  `PaperLib.HasStrictFDerivAt.exists_isOpen_contDiffOn_modulation`,
  `PaperLib.HasStrictFDerivAt.eventually_contDiffAt_modulationParam`,
  `PaperLib.HasStrictFDerivAt.eventually_contDiffAt_modulationResidual`,
  `PaperLib.HasStrictFDerivAt.exists_pos_eventually_norm_modulation_le`: base-point values, local
  orthogonality, local uniqueness, strict Fréchet derivatives, pointwise and open-neighborhood
  $C^n$ smoothness (including $n = \infty$), and local linear norm bounds for the modulation
  decomposition.
- `PaperLib.ContinuousLinearMap.hasStrictFDerivAt_euclideanFirstAxisProfile`,
  `PaperLib.ContinuousLinearMap.modulationCouplingOp_euclidean_proj_zero_eq`,
  `PaperLib.ContinuousLinearMap.isInvertible_modulationCouplingOp_euclidean_proj_zero`,
  `PaperLib.ContinuousLinearMap.modulationCouplingOp_euclidean_proj_one_eq`,
  `PaperLib.ContinuousLinearMap.not_isInvertible_modulationCouplingOp_euclidean_proj_one`,
  `PaperLib.ContinuousLinearMap.modulationOrthogonalityMap_euclidean_proj_zero_eq_zero_iff`,
  `PaperLib.ContinuousLinearMap.euclidean_proj_zero_residual_eq`,
  `PaperLib.ContinuousLinearMap.eventuallyEq_modulationParam_and_residual_euclidean_proj_zero`:
  domain-authentic nontrivial positive and negative modulation coupling witnesses and induced
  coordinate decomposition on `EuclideanSpace ℝ (Fin 2)`.

## References

- M. I. Weinstein, *Modulational Stability of Ground States of Nonlinear Schrödinger Equations*,
  SIAM J. Math. Anal. 16 (1985), no. 3, 472–491. DOI: 10.1137/0516034.
- R. L. Pego and M. I. Weinstein, *Asymptotic stability of solitary waves*,
  Commun. Math. Phys. 164 (1994), no. 2, 305–349. DOI: 10.1007/bf02101705.
- R. Temam, *Navier–Stokes Equations and Nonlinear Functional Analysis*,
  SIAM, 1995. ISBN: 9780898713404, DOI: 10.1137/1.9781611970050.
- J. P. Boyd, *Weakly Nonlocal Solitary Waves and Beyond-All-Orders Asymptotics*,
  Springer, 1998. ISBN: 9781461376705, DOI: 10.1007/978-1-4615-5825-5.
- M. J. Ablowitz, *Nonlinear Dispersive Waves*,
  Cambridge University Press, 2011. ISBN: 9780511998324, DOI: 10.1017/cbo9780511998324.
- F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*,
  Springer, 2014. ISBN: 9781493921805, DOI: 10.1007/978-1-4939-2181-2.

## Tags

modulation theory, implicit function theorem, multi-soliton, oblique projection, Neumann series
-/

public section

open Filter Asymptotics
open scoped Topology ContDiff

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section OrthogonalityMap

variable {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nonlinear modulation orthogonality map `(u, p) ↦ Λ p (u - Φ p)` associated with a profile
family `Φ : P → E` and a family of continuous linear orthogonality functionals
`Λ : P → E →L[ℝ] F`. -/
def modulationOrthogonalityMap (Φ : P → E) (Λ : P → E →L[ℝ] F) (q : E × P) : F :=
  Λ q.2 (q.1 - Φ q.2)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.modulationOrthogonalityMap`. -/
lemma modulationOrthogonalityMap_def (Φ : P → E) (Λ : P → E →L[ℝ] F) :
    modulationOrthogonalityMap Φ Λ = fun q ↦ Λ q.2 (q.1 - Φ q.2) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.modulationOrthogonalityMap`. -/
@[grind =]
lemma modulationOrthogonalityMap_apply (Φ : P → E) (Λ : P → E →L[ℝ] F) (q : E × P) :
    modulationOrthogonalityMap Φ Λ q = Λ q.2 (q.1 - Φ q.2) := by
  rfl

/-- Along the profile graph `(Φ p, p)`, the modulation orthogonality map vanishes identically. -/
@[simp, grind =]
lemma modulationOrthogonalityMap_profile_self (Φ : P → E) (Λ : P → E →L[ℝ] F) (p : P) :
    modulationOrthogonalityMap Φ Λ (Φ p, p) = 0 := by
  rw [modulationOrthogonalityMap_apply]
  simp

end OrthogonalityMap

section CouplingAndProjection

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linearized modulation coupling operator `Λ₀ ∘L Φ' : P →L[ℝ] F` pairing the tangent map
`Φ' : P →L[ℝ] E` of the profile manifold with the reference orthogonality functional
`Λ₀ : E →L[ℝ] F`. -/
def modulationCouplingOp (Λ₀ : E →L[ℝ] F) (Φ' : P →L[ℝ] E) : P →L[ℝ] F :=
  Λ₀.comp Φ'

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.modulationCouplingOp`. -/
lemma modulationCouplingOp_def (Λ₀ : E →L[ℝ] F) (Φ' : P →L[ℝ] E) :
    modulationCouplingOp Λ₀ Φ' = Λ₀.comp Φ' := by
  rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.modulationCouplingOp`. -/
@[simp, grind =]
lemma modulationCouplingOp_apply (Λ₀ : E →L[ℝ] F) (Φ' : P →L[ℝ] E) (p : P) :
    modulationCouplingOp Λ₀ Φ' p = Λ₀ (Φ' p) := by
  rfl

/-- The oblique modulation residual projection `id - Φ' ∘L (Minv ∘L Λ₀) : E →L[ℝ] E` associated
with a profile derivative `Φ'`, an orthogonality functional `Λ₀`, and an inverse coupling operator
`Minv : F →L[ℝ] P`. -/
def modulationResidualProj (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F) (Minv : F →L[ℝ] P) :
    E →L[ℝ] E :=
  _root_.ContinuousLinearMap.id ℝ E - Φ'.comp (Minv.comp Λ₀)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.modulationResidualProj`. -/
lemma modulationResidualProj_def (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F) (Minv : F →L[ℝ] P) :
    modulationResidualProj Φ' Λ₀ Minv =
      _root_.ContinuousLinearMap.id ℝ E - Φ'.comp (Minv.comp Λ₀) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.modulationResidualProj`. -/
@[simp, grind =]
lemma modulationResidualProj_apply (Φ' : P →L[ℝ] E) (Λ₀ : E →L[ℝ] F) (Minv : F →L[ℝ] P)
    (u : E) :
    modulationResidualProj Φ' Λ₀ Minv u = u - Φ' (Minv (Λ₀ u)) := by
  rfl

/-- If `Minv` is a right inverse to `Λ₀ ∘L Φ'`, then `Λ₀` annihilates the oblique residual
projection `PaperLib.ContinuousLinearMap.modulationResidualProj Φ' Λ₀ Minv`. -/
theorem comp_modulationResidualProj_eq_zero {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F}
    {Minv : F →L[ℝ] P} (hRight : (Λ₀.comp Φ').comp Minv = _root_.ContinuousLinearMap.id ℝ F) :
    Λ₀.comp (modulationResidualProj Φ' Λ₀ Minv) = 0 := by
  ext u
  have hu := DFunLike.congr_fun hRight (Λ₀ u)
  simp only [comp_apply, id_apply] at hu
  simp [hu]

/-- If `Minv` is a left inverse to `Λ₀ ∘L Φ'`, then the oblique residual projection
`PaperLib.ContinuousLinearMap.modulationResidualProj Φ' Λ₀ Minv` annihilates `Φ'`. -/
theorem modulationResidualProj_comp_eq_zero {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F}
    {Minv : F →L[ℝ] P} (hLeft : Minv.comp (Λ₀.comp Φ') = _root_.ContinuousLinearMap.id ℝ P) :
    (modulationResidualProj Φ' Λ₀ Minv).comp Φ' = 0 := by
  ext p
  have hp := DFunLike.congr_fun hLeft p
  simp only [comp_apply, id_apply] at hp
  simp [hp]

/-- If `Minv` is a right inverse to `Λ₀ ∘L Φ'`, then
`PaperLib.ContinuousLinearMap.modulationResidualProj` is idempotent. -/
theorem modulationResidualProj_idem {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F}
    {Minv : F →L[ℝ] P} (hRight : (Λ₀.comp Φ').comp Minv = _root_.ContinuousLinearMap.id ℝ F) :
    (modulationResidualProj Φ' Λ₀ Minv).comp (modulationResidualProj Φ' Λ₀ Minv) =
      modulationResidualProj Φ' Λ₀ Minv := by
  ext u
  have hu := DFunLike.congr_fun (comp_modulationResidualProj_eq_zero hRight) u
  simp only [comp_apply, zero_apply] at hu
  rw [comp_apply, modulationResidualProj_apply, hu, map_zero, map_zero, sub_zero]

/-- If `Minv` is a right inverse to `Λ₀ ∘L Φ'`, then the linear range of
`PaperLib.ContinuousLinearMap.modulationResidualProj Φ' Λ₀ Minv` equals `LinearMap.ker Λ₀`. -/
theorem range_modulationResidualProj_eq_ker {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F}
    {Minv : F →L[ℝ] P} (hRight : (Λ₀.comp Φ').comp Minv = _root_.ContinuousLinearMap.id ℝ F) :
    LinearMap.range (modulationResidualProj Φ' Λ₀ Minv : E →ₗ[ℝ] E) =
      LinearMap.ker (Λ₀ : E →ₗ[ℝ] F) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
  constructor
  · rintro ⟨u, rfl⟩
    have hu := DFunLike.congr_fun (comp_modulationResidualProj_eq_zero hRight) u
    simpa using hu
  · intro hv
    refine ⟨v, ?_⟩
    simp [hv]

/-- If `Minv` is a left inverse to `Λ₀ ∘L Φ'`, then the linear kernel of
`PaperLib.ContinuousLinearMap.modulationResidualProj Φ' Λ₀ Minv` equals `LinearMap.range Φ'`. -/
theorem ker_modulationResidualProj_eq_range {Φ' : P →L[ℝ] E} {Λ₀ : E →L[ℝ] F}
    {Minv : F →L[ℝ] P} (hLeft : Minv.comp (Λ₀.comp Φ') = _root_.ContinuousLinearMap.id ℝ P) :
    LinearMap.ker (modulationResidualProj Φ' Λ₀ Minv : E →ₗ[ℝ] E) =
      LinearMap.range (Φ' : P →ₗ[ℝ] E) := by
  ext u
  simp only [LinearMap.mem_ker, LinearMap.mem_range, coe_coe]
  constructor
  · intro hu
    rw [modulationResidualProj_apply, sub_eq_zero] at hu
    exact ⟨Minv (Λ₀ u), hu.symm⟩
  · rintro ⟨p, rfl⟩
    have hp := DFunLike.congr_fun (modulationResidualProj_comp_eq_zero hLeft) p
    simpa using hp

end CouplingAndProjection

section WeakInteraction

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weak-interaction perturbation invertibility criterion: if `D : P ≃L[ℝ] F` is a continuous
linear equivalence on a Banach space `P` and `M : P →L[ℝ] F` satisfies
`‖D.symm.comp (M - D)‖ < 1`, then `M` is invertible as a continuous linear map. -/
theorem isInvertible_of_norm_comp_sub_lt_one (D : P ≃L[ℝ] F) {M : P →L[ℝ] F}
    (h : ‖(D.symm : F →L[ℝ] P).comp (M - (D : P →L[ℝ] F))‖ < 1) :
    M.IsInvertible := by
  have hnorm : ‖(1 : P →L[ℝ] P) - (D.symm : F →L[ℝ] P).comp M‖ < 1 := by
    have heq : (1 : P →L[ℝ] P) - (D.symm : F →L[ℝ] P).comp M =
        -((D.symm : F →L[ℝ] P).comp (M - (D : P →L[ℝ] F))) := by
      ext x
      simp
    rw [heq, norm_neg]
    exact h
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm
  rw [sub_sub_cancel] at hu
  let e₀ : P ≃L[ℝ] P := ContinuousLinearEquiv.unitsEquiv ℝ P u
  refine ⟨e₀.trans D, ?_⟩
  ext x
  have hx : e₀ x = D.symm (M x) := by
    change (u : P →L[ℝ] P) x = ((D.symm : F →L[ℝ] P).comp M) x
    rw [hu]
  simp [hx]

/-- Weak-interaction operator-norm product criterion: if `D : P ≃L[ℝ] F` is a continuous linear
equivalence on a Banach space `P` and `‖D.symm‖ * ‖M - D‖ < 1`, then `M` is invertible as a
continuous linear map. -/
theorem isInvertible_of_norm_mul_norm_sub_lt_one (D : P ≃L[ℝ] F) {M : P →L[ℝ] F}
    (h : ‖(D.symm : F →L[ℝ] P)‖ * ‖M - (D : P →L[ℝ] F)‖ < 1) :
    M.IsInvertible :=
  isInvertible_of_norm_comp_sub_lt_one D
    ((opNorm_comp_le (D.symm : F →L[ℝ] P) (M - (D : P →L[ℝ] F))).trans_lt h)

end WeakInteraction

end PaperLib.ContinuousLinearMap

namespace PaperLib.HasStrictFDerivAt

open _root_.HasStrictFDerivAt

section DerivOrthogonality

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Φ : P → E} {Φ' : P →L[ℝ] E} {Λ : P → E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {p₀ : P}

/-- Strict Fréchet derivative of `PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ` at
the profile point `(Φ p₀, p₀)`: since `Φ p₀ - Φ p₀ = 0`, the derivative `Λ'` of `Λ` drops out and
the linearization reduces to `(v, q) ↦ Λ p₀ v - (Λ p₀ ∘L Φ') q`. -/
theorem hasStrictFDerivAt_modulationOrthogonalityMap
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀) :
    _root_.HasStrictFDerivAt (PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ)
      ((Λ p₀).comp (_root_.ContinuousLinearMap.fst ℝ E P) -
        (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').comp
          (_root_.ContinuousLinearMap.snd ℝ E P))
      (Φ p₀, p₀) := by
  have hL : _root_.HasStrictFDerivAt (fun q : E × P ↦ Λ q.2)
      (Λ'.comp (_root_.ContinuousLinearMap.snd ℝ E P)) (Φ p₀, p₀) :=
    hΛ.comp (Φ p₀, p₀) hasStrictFDerivAt_snd
  have hR : _root_.HasStrictFDerivAt (fun q : E × P ↦ q.1 - Φ q.2)
      (_root_.ContinuousLinearMap.fst ℝ E P -
        Φ'.comp (_root_.ContinuousLinearMap.snd ℝ E P)) (Φ p₀, p₀) :=
    hasStrictFDerivAt_fst.sub (hΦ.comp (Φ p₀, p₀) hasStrictFDerivAt_snd)
  have hB : _root_.HasStrictFDerivAt
      (PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ) _ (Φ p₀, p₀) :=
    (_root_.ContinuousLinearMap.id ℝ (E →L[ℝ] F)).hasStrictFDerivAt_of_bilinear hL hR
  refine hB.congr_fderiv ?_
  ext <;> simp

private lemma partialDeriv_modulationOrthogonalityMap :
    (((Λ p₀).comp (_root_.ContinuousLinearMap.fst ℝ E P) -
      (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').comp
        (_root_.ContinuousLinearMap.snd ℝ E P)) ∘L
      _root_.ContinuousLinearMap.inr ℝ E P) =
    (ContinuousLinearEquiv.neg ℝ : F ≃L[ℝ] F).toContinuousLinearMap.comp
      (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ') := by
  ext q
  simp

/-- If the modulation coupling operator `Λ p₀ ∘L Φ'` is invertible, then the partial Fréchet
derivative of `PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ` at `(Φ p₀, p₀)` along
`P` is invertible. -/
theorem isInvertible_partial_modulationOrthogonalityMap
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    (((Λ p₀).comp (_root_.ContinuousLinearMap.fst ℝ E P) -
      (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').comp
        (_root_.ContinuousLinearMap.snd ℝ E P)) ∘L
      _root_.ContinuousLinearMap.inr ℝ E P).IsInvertible := by
  rw [partialDeriv_modulationOrthogonalityMap]
  exact _root_.ContinuousLinearMap.isInvertible_equiv_comp.mpr hM

end DerivOrthogonality

section ImplicitDecomposition

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {Φ : P → E} {Φ' : P →L[ℝ] E} {Λ : P → E →L[ℝ] F} {Λ' : P →L[ℝ] E →L[ℝ] F} {p₀ : P}

/-- Local implicit modulation parameter map `u ↦ p(u)` defined for `u : E` near `Φ p₀` by solving
`Λ (p(u)) (u - Φ (p(u))) = 0` via the Banach-space implicit function theorem. -/
noncomputable def modulationParam
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    E → P :=
  (hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ).implicitFunctionOfProdDomain
    (isInvertible_partial_modulationOrthogonalityMap hM)

/-- Definitional unfolding of `PaperLib.HasStrictFDerivAt.modulationParam`. -/
lemma modulationParam_def
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    modulationParam hΦ hΛ hM =
      (hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ).implicitFunctionOfProdDomain
        (isInvertible_partial_modulationOrthogonalityMap hM) := by
  rfl

/-- Local modulation residual `u ↦ u - Φ (p(u))` associated with the implicit modulation parameter
map `PaperLib.HasStrictFDerivAt.modulationParam`. -/
noncomputable def modulationResidual
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    (u : E) : E :=
  u - Φ (modulationParam hΦ hΛ hM u)

/-- Definitional unfolding of `PaperLib.HasStrictFDerivAt.modulationResidual`. -/
lemma modulationResidual_def
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    (u : E) :
    modulationResidual hΦ hΛ hM u = u - Φ (modulationParam hΦ hΛ hM u) := by
  rfl

/-- At the reference profile state `Φ p₀`, the modulation parameter recovers `p₀`. -/
@[simp, grind =]
theorem modulationParam_self
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    modulationParam hΦ hΛ hM (Φ p₀) = p₀ :=
  ((hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ
    ).eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (isInvertible_partial_modulationOrthogonalityMap hM)).self_of_nhds.mp rfl

/-- At the reference profile state `Φ p₀`, the modulation residual vanishes. -/
@[simp, grind =]
theorem modulationResidual_self
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    modulationResidual hΦ hΛ hM (Φ p₀) = 0 := by
  rw [modulationResidual_def, modulationParam_self, sub_self]

/-- In a neighborhood of `Φ p₀`, the modulation residual satisfies the nonlinear orthogonality
condition `Λ (p(u)) (u - Φ (p(u))) = 0`. -/
theorem eventually_orthogonality_modulationResidual
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    ∀ᶠ u in 𝓝 (Φ p₀),
      Λ (modulationParam hΦ hΛ hM u) (modulationResidual hΦ hΛ hM u) = 0 := by
  simpa [modulationParam_def, modulationResidual_def,
    PaperLib.ContinuousLinearMap.modulationOrthogonalityMap_apply] using
    (hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ
      ).eventually_apply_implicitFunctionOfProdDomain
        (isInvertible_partial_modulationOrthogonalityMap hM)

/-- Local uniqueness of the modulation parameter: in a neighborhood of `(Φ p₀, p₀)` in `E × P`,
the orthogonality constraint `Λ p (u - Φ p) = 0` holds if and only if `p` equals
`PaperLib.HasStrictFDerivAt.modulationParam hΦ hΛ hM u`. -/
theorem eventually_modulationOrthogonalityMap_eq_zero_iff
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    ∀ᶠ q : E × P in 𝓝 (Φ p₀, p₀),
      PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ q = 0 ↔
        modulationParam hΦ hΛ hM q.1 = q.2 := by
  simpa [modulationParam_def] using
    (hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ
      ).eventually_apply_eq_iff_implicitFunctionOfProdDomain
        (isInvertible_partial_modulationOrthogonalityMap hM)

/-- Strict Fréchet derivative of the modulation parameter map at `Φ p₀`: if `eM : P ≃L[ℝ] F`
represents the coupling operator `Λ p₀ ∘L Φ'`, then the derivative of `modulationParam` at `Φ p₀`
is `eM.symm ∘L Λ p₀`. -/
theorem hasStrictFDerivAt_modulationParam
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    (eM : P ≃L[ℝ] F)
    (heM : (eM : P →L[ℝ] F) = PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ') :
    _root_.HasStrictFDerivAt (modulationParam hΦ hΛ hM)
      ((eM.symm : F →L[ℝ] P).comp (Λ p₀)) (Φ p₀) := by
  have hD := (hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ
    ).hasStrictFDerivAt_implicitFunctionOfProdDomain
      (isInvertible_partial_modulationOrthogonalityMap hM)
  refine hD.congr_fderiv ?_
  rw [partialDeriv_modulationOrthogonalityMap, ← heM]
  ext v
  simp

/-- Strict Fréchet derivative of the modulation residual map at `Φ p₀`: if `eM : P ≃L[ℝ] F`
represents the coupling operator `Λ p₀ ∘L Φ'`, then the derivative of `modulationResidual` at
`Φ p₀` is the oblique projection
`PaperLib.ContinuousLinearMap.modulationResidualProj Φ' (Λ p₀) eM.symm`. -/
theorem hasStrictFDerivAt_modulationResidual
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    (eM : P ≃L[ℝ] F)
    (heM : (eM : P →L[ℝ] F) = PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ') :
    _root_.HasStrictFDerivAt (modulationResidual hΦ hΛ hM)
      (PaperLib.ContinuousLinearMap.modulationResidualProj Φ' (Λ p₀) (eM.symm : F →L[ℝ] P))
      (Φ p₀) := by
  have hP := hasStrictFDerivAt_modulationParam hΦ hΛ hM eM heM
  have hComp : _root_.HasStrictFDerivAt (fun u ↦ Φ (modulationParam hΦ hΛ hM u))
      (Φ'.comp ((eM.symm : F →L[ℝ] P).comp (Λ p₀))) (Φ p₀) := by
    have hΦ' : _root_.HasStrictFDerivAt Φ Φ' (modulationParam hΦ hΛ hM (Φ p₀)) := by
      rwa [modulationParam_self]
    exact hΦ'.comp (Φ p₀) hP
  exact (hasStrictFDerivAt_id (Φ p₀)).sub hComp

/-- $C^n$ regularity of the modulation parameter map at `Φ p₀` when `Φ` and `Λ` are $C^n$ at `p₀`
with `n ≠ 0`. -/
theorem contDiffAt_modulationParam
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    {n : ℕ∞ω} (hcΦ : ContDiffAt ℝ n Φ p₀) (hcΛ : ContDiffAt ℝ n Λ p₀) (hn : n ≠ 0) :
    ContDiffAt ℝ n (modulationParam hΦ hΛ hM) (Φ p₀) := by
  rw [modulationParam_def, implicitFunctionOfProdDomain_def]
  set φ := (hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ).implicitFunctionDataOfProdDomain
    (isInvertible_partial_modulationOrthogonalityMap hM)
  have hcOrth : ContDiffAt ℝ n
      (PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ) (Φ p₀, p₀) := by
    have h1 : ContDiffAt ℝ n (fun q : E × P ↦ Λ q.2) (Φ p₀, p₀) :=
      hcΛ.comp (Φ p₀, p₀) contDiffAt_snd
    have h2 : ContDiffAt ℝ n (fun q : E × P ↦ q.1 - Φ q.2) (Φ p₀, p₀) :=
      contDiffAt_fst.sub (hcΦ.comp (Φ p₀, p₀) contDiffAt_snd)
    exact h1.clm_apply h2
  have hφ : ContDiffAt ℝ n φ.implicitFunction.uncurry
      (PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ (Φ p₀, p₀), Φ p₀) := by
    simpa [φ] using φ.contDiffAt_implicitFunction
      (by simpa [φ] using hcOrth) (by simpa [φ] using contDiffAt_fst) hn
  fun_prop

/-- $C^n$ regularity of the modulation residual map at `Φ p₀` when `Φ` and `Λ` are $C^n$ at `p₀`
with `n ≠ 0`. -/
theorem contDiffAt_modulationResidual
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    {n : ℕ∞ω} (hcΦ : ContDiffAt ℝ n Φ p₀) (hcΛ : ContDiffAt ℝ n Λ p₀) (hn : n ≠ 0) :
    ContDiffAt ℝ n (modulationResidual hΦ hΛ hM) (Φ p₀) := by
  have hP := contDiffAt_modulationParam hΦ hΛ hM hcΦ hcΛ hn
  have hcΦ' : ContDiffAt ℝ n Φ (modulationParam hΦ hΛ hM (Φ p₀)) := by
    rwa [modulationParam_self]
  exact contDiffAt_id.sub (hcΦ'.comp (Φ p₀) hP)

/-- Open-neighborhood $C^n$ regularity of the modulation decomposition for any smoothness order
`n : ℕ∞ω` (including `n = ∞`): if `Φ` and `Λ` are $C^n$ on an open neighborhood `V` of `p₀`, then
there exists a single open neighborhood `U` of `Φ p₀` mapped into `V` by `modulationParam` on which
both `modulationParam` and `modulationResidual` are $C^n$. -/
theorem exists_isOpen_contDiffOn_modulation
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    {V : Set P} {n : ℕ∞ω} (hV : IsOpen V) (hp₀ : p₀ ∈ V)
    (hcΦ : ContDiffOn ℝ n Φ V) (hcΛ : ContDiffOn ℝ n Λ V) :
    ∃ U : Set E, IsOpen U ∧ Φ p₀ ∈ U ∧
      (∀ u ∈ U, modulationParam hΦ hΛ hM u ∈ V) ∧
      ContDiffOn ℝ n (modulationParam hΦ hΛ hM) U ∧
      ContDiffOn ℝ n (modulationResidual hΦ hΛ hM) U := by
  let φ := (hasStrictFDerivAt_modulationOrthogonalityMap hΦ hΛ).implicitFunctionDataOfProdDomain
    (isInvertible_partial_modulationOrthogonalityMap hM)
  let e₀ := φ.hasStrictFDerivAt.toOpenPartialHomeomorph φ.prodFun
  let s : Set (E × P) := Set.univ ×ˢ V
  have hs : IsOpen s := isOpen_univ.prod hV
  let e := e₀.restrOpen s hs
  let U : Set E := (fun u ↦ ((0 : F), u)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hpt_e : (Φ p₀, p₀) ∈ e.source := by
    change (Φ p₀, p₀) ∈ e₀.source ∩ s
    refine ⟨?_, trivial, hp₀⟩
    simpa only [e₀, φ, pt_implicitFunctionDataOfProdDomain] using
      φ.hasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
  have hp₀U : Φ p₀ ∈ U := by
    change ((0 : F), Φ p₀) ∈ e.target
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen, e₀, φ,
      toOpenPartialHomeomorph_coe, ImplicitFunctionData.prodFun_apply,
      leftFun_implicitFunctionDataOfProdDomain, rightFun_implicitFunctionDataOfProdDomain,
      PaperLib.ContinuousLinearMap.modulationOrthogonalityMap_profile_self] using
      e.map_source hpt_e
  have hparam_eq : ∀ u, modulationParam hΦ hΛ hM u = (e.symm (0, u)).2 := by
    intro u
    simp only [modulationParam_def, implicitFunctionOfProdDomain_def,
      ImplicitFunctionData.implicitFunction_def, Function.curry_apply,
      PaperLib.ContinuousLinearMap.modulationOrthogonalityMap_profile_self,
      e, OpenPartialHomeomorph.coe_restrOpen_symm, e₀, φ]
  have hmaps : ∀ u ∈ U, modulationParam hΦ hΛ hM u ∈ V := by
    intro u hu
    rw [hparam_eq u]
    exact (e.map_target hu).2.2
  have hinv : ContDiffOn ℝ n e.symm e.target := by
    intro y hy
    have hxe : e.symm y ∈ e.source := e.map_target hy
    have hy₀ : y ∈ e₀.target := by
      rw [← e.right_inv hy]
      exact e₀.map_source hxe.1
    have hpV : (e₀.symm y).2 ∈ V := by
      simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hxe.2.2
    have hprodAt : ContDiffAt ℝ n φ.prodFun (e₀.symm y) := by
      have hcL : ContDiffAt ℝ n (fun q : E × P ↦ Λ q.2) (e₀.symm y) :=
        (hcΛ.contDiffAt (hV.mem_nhds hpV)).comp (e₀.symm y) contDiffAt_snd
      have hcR : ContDiffAt ℝ n (fun q : E × P ↦ q.1 - Φ q.2) (e₀.symm y) :=
        contDiffAt_fst.sub ((hcΦ.contDiffAt (hV.mem_nhds hpV)).comp (e₀.symm y) contDiffAt_snd)
      have hcOrth : ContDiffAt ℝ n
          (PaperLib.ContinuousLinearMap.modulationOrthogonalityMap Φ Λ) (e₀.symm y) :=
        hcL.clm_apply hcR
      convert hcOrth.prodMk contDiffAt_fst using 1
      funext q
      simp only [ImplicitFunctionData.prodFun_apply, φ,
        leftFun_implicitFunctionDataOfProdDomain, rightFun_implicitFunctionDataOfProdDomain]
    have hiAt : ContDiffAt ℝ n e₀.symm y :=
      φ.hasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm hy₀ hprodAt
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hiAt.contDiffWithinAt
  have hcParam : ContDiffOn ℝ n (modulationParam hΦ hΛ hM) U := by
    have hcomp : ContDiffOn ℝ n (fun u ↦ (e.symm (0, u)).2) U :=
      (hinv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hu ↦ hu).snd
    exact hcomp.congr fun u _ ↦ hparam_eq u
  have hcRes : ContDiffOn ℝ n (modulationResidual hΦ hΛ hM) U :=
    contDiffOn_id.sub (hcΦ.comp hcParam hmaps)
  exact ⟨U, hU, hp₀U, hmaps, hcParam, hcRes⟩

private lemma eventually_contDiffAt_modulation
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    {n : ℕ∞ω} (hcΦ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ n Φ p)
    (hcΛ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ n Λ p) :
    ∀ᶠ u in 𝓝 (Φ p₀), ContDiffAt ℝ n (modulationParam hΦ hΛ hM) u ∧
      ContDiffAt ℝ n (modulationResidual hΦ hΛ hM) u := by
  let V : Set P := interior {p : P | ContDiffAt ℝ n Φ p ∧ ContDiffAt ℝ n Λ p}
  have hp₀ : p₀ ∈ V := mem_interior_iff_mem_nhds.mpr (hcΦ.and hcΛ)
  have hcΦ_on : ContDiffOn ℝ n Φ V := fun _ hp ↦ (interior_subset hp).1.contDiffWithinAt
  have hcΛ_on : ContDiffOn ℝ n Λ V := fun _ hp ↦ (interior_subset hp).2.contDiffWithinAt
  obtain ⟨U, hU, hp₀U, _, hcParam, hcRes⟩ :=
    exists_isOpen_contDiffOn_modulation hΦ hΛ hM isOpen_interior hp₀ hcΦ_on hcΛ_on
  filter_upwards [hU.mem_nhds hp₀U] with u hu using
    ⟨hcParam.contDiffAt (hU.mem_nhds hu), hcRes.contDiffAt (hU.mem_nhds hu)⟩

/-- Eventual $C^n$ regularity of `PaperLib.HasStrictFDerivAt.modulationParam` on a neighborhood of
`Φ p₀` for any smoothness order `n : ℕ∞ω` (including `n = ∞`) when `Φ` and `Λ` are eventually $C^n$
near `p₀`. -/
theorem eventually_contDiffAt_modulationParam
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    {n : ℕ∞ω} (hcΦ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ n Φ p)
    (hcΛ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ n Λ p) :
    ∀ᶠ u in 𝓝 (Φ p₀), ContDiffAt ℝ n (modulationParam hΦ hΛ hM) u :=
  (eventually_contDiffAt_modulation hΦ hΛ hM hcΦ hcΛ).mono fun _ h ↦ h.1

/-- Eventual $C^n$ regularity of `PaperLib.HasStrictFDerivAt.modulationResidual` on a neighborhood
of `Φ p₀` for any smoothness order `n : ℕ∞ω` (including `n = ∞`) when `Φ` and `Λ` are eventually
$C^n$ near `p₀`. -/
theorem eventually_contDiffAt_modulationResidual
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible)
    {n : ℕ∞ω} (hcΦ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ n Φ p)
    (hcΛ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ n Λ p) :
    ∀ᶠ u in 𝓝 (Φ p₀), ContDiffAt ℝ n (modulationResidual hΦ hΛ hM) u :=
  (eventually_contDiffAt_modulation hΦ hΛ hM hcΦ hcΛ).mono fun _ h ↦ h.2

/-- Local linear norm bounds for the modulation parameter deviation and residual near `Φ p₀`:
there exists `C > 0` such that `‖p(u) - p₀‖ ≤ C * ‖u - Φ p₀‖` and
`‖u - Φ(p(u))‖ ≤ C * ‖u - Φ p₀‖` eventually for `u` in `𝓝 (Φ p₀)`. -/
theorem exists_pos_eventually_norm_modulation_le
    (hΦ : _root_.HasStrictFDerivAt Φ Φ' p₀) (hΛ : _root_.HasStrictFDerivAt Λ Λ' p₀)
    (hM : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible) :
    ∃ C > 0, ∀ᶠ u in 𝓝 (Φ p₀),
      ‖modulationParam hΦ hΛ hM u - p₀‖ ≤ C * ‖u - Φ p₀‖ ∧
        ‖modulationResidual hΦ hΛ hM u‖ ≤ C * ‖u - Φ p₀‖ := by
  rcases hM with ⟨eM, heM⟩
  have hM' : (PaperLib.ContinuousLinearMap.modulationCouplingOp (Λ p₀) Φ').IsInvertible :=
    ⟨eM, heM⟩
  have hP : (fun u ↦ modulationParam hΦ hΛ hM' u - p₀) =O[𝓝 (Φ p₀)] fun u ↦ u - Φ p₀ := by
    simpa only [modulationParam_self] using
      (hasStrictFDerivAt_modulationParam hΦ hΛ hM' eM heM).hasFDerivAt.isBigO_sub
  have hR : (fun u ↦ modulationResidual hΦ hΛ hM' u) =O[𝓝 (Φ p₀)] fun u ↦ u - Φ p₀ := by
    simpa only [modulationResidual_self, sub_zero] using
      (hasStrictFDerivAt_modulationResidual hΦ hΛ hM' eM heM).hasFDerivAt.isBigO_sub
  obtain ⟨C₁, hC₁pos, hC₁⟩ := isBigO_iff'.mp hP
  obtain ⟨C₂, _, hC₂⟩ := isBigO_iff'.mp hR
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁pos, ?_⟩
  filter_upwards [hC₁, hC₂] with u hu₁ hu₂
  exact ⟨hu₁.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg _)),
    hu₂.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg _))⟩

end ImplicitDecomposition

end PaperLib.HasStrictFDerivAt

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section Witnesses

/-- Continuous linear tangent map `t ↦ (t, 0)` of the first-coordinate profile curve in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanFirstAxisDeriv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (_root_.ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ![1, 0])

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.euclideanFirstAxisDeriv`. -/
lemma euclideanFirstAxisDeriv_def :
    euclideanFirstAxisDeriv =
      (_root_.ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 ![1, 0]) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.euclideanFirstAxisDeriv`. -/
@[simp, grind =]
lemma euclideanFirstAxisDeriv_apply (t : ℝ) :
    euclideanFirstAxisDeriv t = WithLp.toLp 2 ![t, 0] := by
  ext i
  fin_cases i <;> simp [euclideanFirstAxisDeriv]

/-- The profile curve `t ↦ WithLp.toLp 2 ![t, 0]` in `EuclideanSpace ℝ (Fin 2)` has strict Fréchet
derivative `PaperLib.ContinuousLinearMap.euclideanFirstAxisDeriv` at every parameter `t₀ : ℝ`. -/
theorem hasStrictFDerivAt_euclideanFirstAxisProfile (t₀ : ℝ) :
    _root_.HasStrictFDerivAt (fun t : ℝ ↦ (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2)))
      euclideanFirstAxisDeriv t₀ := by
  have heq : (fun t : ℝ ↦ (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2))) =
      euclideanFirstAxisDeriv := by
    ext t
    rw [euclideanFirstAxisDeriv_apply]
  rw [heq]
  exact euclideanFirstAxisDeriv.hasStrictFDerivAt

/-- Pairing the first-axis profile derivative `euclideanFirstAxisDeriv` with the aligned first
coordinate projection `EuclideanSpace.proj 0` yields the identity operator on `ℝ`. -/
theorem modulationCouplingOp_euclidean_proj_zero_eq :
    modulationCouplingOp
      ((fun _ : ℝ ↦ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
      euclideanFirstAxisDeriv = _root_.ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp

/-- Domain-authentic positive witness on `EuclideanSpace ℝ (Fin 2)`: pairing the first-axis
profile derivative with the aligned functional `Λ₊ _ = EuclideanSpace.proj 0` at `0` yields an
invertible modulation coupling operator. -/
theorem isInvertible_modulationCouplingOp_euclidean_proj_zero :
    (modulationCouplingOp
      ((fun _ : ℝ ↦ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
      euclideanFirstAxisDeriv).IsInvertible := by
  rw [modulationCouplingOp_euclidean_proj_zero_eq]
  exact isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℝ)

/-- Pairing the first-axis profile derivative `euclideanFirstAxisDeriv` with the orthogonal second
coordinate projection `EuclideanSpace.proj 1` yields the zero operator on `ℝ`. -/
theorem modulationCouplingOp_euclidean_proj_one_eq :
    modulationCouplingOp
      ((fun _ : ℝ ↦ (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
      euclideanFirstAxisDeriv = 0 := by
  ext
  simp

/-- Domain-authentic negative witness on `EuclideanSpace ℝ (Fin 2)`: pairing the first-axis
profile derivative with the orthogonal functional `Λ₀ _ = EuclideanSpace.proj 1` at `0` yields a
non-invertible modulation coupling operator. -/
theorem not_isInvertible_modulationCouplingOp_euclidean_proj_one :
    ¬ (modulationCouplingOp
      ((fun _ : ℝ ↦ (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
      euclideanFirstAxisDeriv).IsInvertible := by
  rw [modulationCouplingOp_euclidean_proj_one_eq, isInvertible_zero_iff]
  rintro ⟨hsub, _⟩
  exact not_subsingleton ℝ hsub

/-- For the first-axis profile `t ↦ (t, 0)` and the aligned constraint functional
`EuclideanSpace.proj 0` on `EuclideanSpace ℝ (Fin 2)`, the modulation orthogonality map vanishes at
`(x, p)` if and only if `p = x 0`. -/
theorem modulationOrthogonalityMap_euclidean_proj_zero_eq_zero_iff
    (x : EuclideanSpace ℝ (Fin 2)) (p : ℝ) :
    modulationOrthogonalityMap
      (fun t : ℝ ↦ (WithLp.toLp 2 ![t, 0] : EuclideanSpace ℝ (Fin 2)))
      (fun _ : ℝ ↦ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (x, p) = 0 ↔ p = x 0 := by
  simpa [modulationOrthogonalityMap_apply, sub_eq_zero] using (@eq_comm ℝ (x 0) p)

/-- Subtracting the first-axis profile point `(x 0, 0)` from `x : EuclideanSpace ℝ (Fin 2)` leaves
the orthogonal residual `(0, x 1)`. -/
theorem euclidean_proj_zero_residual_eq (x : EuclideanSpace ℝ (Fin 2)) :
    x - (WithLp.toLp 2 ![x 0, 0] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, x 1] := by
  ext i
  fin_cases i <;> simp

/-- Near `(0, 0)` in `EuclideanSpace ℝ (Fin 2)`, the implicit modulation parameter and residual
induced by the first-axis profile `t ↦ (t, 0)` and the aligned constraint `EuclideanSpace.proj 0`
at `p₀ = 0` agree with `x ↦ x 0` and `x ↦ (0, x 1)`. -/
theorem eventuallyEq_modulationParam_and_residual_euclidean_proj_zero :
    PaperLib.HasStrictFDerivAt.modulationParam
        (hasStrictFDerivAt_euclideanFirstAxisProfile 0)
        (hasStrictFDerivAt_const
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0)
        isInvertible_modulationCouplingOp_euclidean_proj_zero
      =ᶠ[𝓝 (WithLp.toLp 2 ![0, 0])]
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∧
    PaperLib.HasStrictFDerivAt.modulationResidual
        (hasStrictFDerivAt_euclideanFirstAxisProfile 0)
        (hasStrictFDerivAt_const
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0)
        isInvertible_modulationCouplingOp_euclidean_proj_zero
      =ᶠ[𝓝 (WithLp.toLp 2 ![0, 0])]
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, x 1]) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, x 0)) :=
    continuous_id.prodMk (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, x 0)) (WithLp.toLp 2 ![0, 0]) =
      ((WithLp.toLp 2 ![(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
    simp
  have huniq := (hcont.tendsto (WithLp.toLp 2 ![0, 0])).eventually
    (hpt ▸ PaperLib.HasStrictFDerivAt.eventually_modulationOrthogonalityMap_eq_zero_iff
      (hasStrictFDerivAt_euclideanFirstAxisProfile 0)
      (hasStrictFDerivAt_const
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0)
      isInvertible_modulationCouplingOp_euclidean_proj_zero)
  have hparam :
      PaperLib.HasStrictFDerivAt.modulationParam
        (hasStrictFDerivAt_euclideanFirstAxisProfile 0)
        (hasStrictFDerivAt_const
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0)
        isInvertible_modulationCouplingOp_euclidean_proj_zero
      =ᶠ[𝓝 (WithLp.toLp 2 ![0, 0])]
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    filter_upwards [huniq] with x hx
    exact hx.mp ((modulationOrthogonalityMap_euclidean_proj_zero_eq_zero_iff x (x 0)).mpr rfl)
  refine ⟨hparam, hparam.mono fun x hx ↦ ?_⟩
  rw [PaperLib.HasStrictFDerivAt.modulationResidual_def, hx, euclidean_proj_zero_residual_eq]

end Witnesses

end PaperLib.ContinuousLinearMap
