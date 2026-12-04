module

public import PaperLib.Geometry.Manifold.LieAlgebroid.Action
public import PaperLib.Geometry.Manifold.LieAlgebroid.Connection
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Basic, Anchor-Pullback, and Dual Lie Algebroid Connections

Given a Lie algebroid `A` on a smooth real vector bundle `V → M` and a `TM`-connection
(covariant derivative) `∇` on a smooth vector bundle `W → M`, pulling back `∇` along the anchor
`ρ : V → TM` defines an `A`-connection `∇_a s := ∇_{ρ(a)} s` (`anchorConnection`). When `W = V`,
the same `TM`-connection also induces the *basic connection*
`∇̄_a u := ∇_{ρ(u)} a + [a, u]` (`basicConnection`), which is `C^∞(M, ℝ)`-linear in `a` and
satisfies the Leibniz rule in `u` along `ρ(a)`. For the tangent Lie algebroid `TM` equipped with a
torsion-free `TM`-connection (in particular, the Levi–Civita connection of any smooth Riemannian
manifold), the basic connection coincides with the original connection.

Moreover, any `A`-connection `conn` on a finite-rank smooth vector bundle `W → M` induces a dual
`A`-connection `conn.dualConnection` on the dual bundle `W* → M` (`x ↦ W x →L[ℝ] ℝ`) uniquely
characterized by the pairing Leibniz identity
`⟨(∇*_a p)(x), u(x)⟩ = (ρ(a) ⟨p, u⟩)(x) - ⟨p(x), (∇_a u)(x)⟩`. In particular, applying duality to
the basic connection produces the dual basic connection `basicDualConnection` on `V*`.

Finally, any finite-dimensional real normed Lie algebra `𝔤` defines a Lie algebroid over the
zero-dimensional model manifold `Fin 0 → ℝ` (`lieAlgebraAlgebroid`) with zero anchor and the
pointwise Lie bracket.

## Main declarations

* `TauCeti.LieAlgebroid.anchorConnection`, `TauCeti.LieAlgebroid.anchorConnection_nabla_apply`:
  the `A`-connection `∇_{ρ(a)} s` pulled back from a `TM`-connection along the anchor.
* `TauCeti.LieAlgebroid.basicConnection`, `TauCeti.LieAlgebroid.basicConnection_nabla_apply`:
  the basic `A`-connection `∇̄_a u = ∇_{ρ(u)} a + [a, u]`.
* `TauCeti.LieAlgebroid.basicConnection_tangent_eq_of_isTorsionFree` and
  `TauCeti.LieAlgebroid.basicConnection_tangent_leviCivita`: for a torsion-free `TM`-connection
  (or the Levi–Civita connection) on `TM`, the basic connection equals the pullback connection.
* `TauCeti.LieAlgebroid.Connection.dualConnection`,
  `TauCeti.LieAlgebroid.Connection.dualConnection_nabla_apply`: the dual `A`-connection on `W*`.
* `TauCeti.LieAlgebroid.basicDualConnection`,
  `TauCeti.LieAlgebroid.basicDualConnection_nabla_apply`: the dual basic `A`-connection `∇̄*` on
  `V*`.
* `TauCeti.LieAlgebroid.lieAlgebraAlgebroid`, `TauCeti.LieAlgebroid.lieAlgebraAlgebroid_anchor`,
  `TauCeti.LieAlgebroid.lieAlgebraAlgebroid_bracket_apply`: a real normed Lie algebra
  as a Lie algebroid over a point.

## References

* R. L. Fernandes, *Lie algebroids, holonomy and characteristic classes*, Adv. Math. 170 (2002),
  119–179.
* M. Crainic and R. L. Fernandes, *Integrability of Lie brackets*, Ann. of Math. 157 (2003),
  575–620.
* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Set VectorField
open scoped ContDiff Topology

namespace TauCeti.LieAlgebroid

/-! ### Anchor-pullback and basic connections -/

section AnchorAndBasic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]

section AnchorPullback

variable {F_W : Type*} [NormedAddCommGroup F_W] [NormedSpace ℝ F_W] {W : M → Type*}
  [TopologicalSpace (TotalSpace F_W W)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle F_W W] [VectorBundle ℝ F_W W]

private theorem contMDiff_covDeriv_anchor (A : LieAlgebroid I F₁ V₁)
    (cov : CovariantDerivative I F_W W) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (s : Cₛ^∞⟮I; F_W, W⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, F_W)) ∞
      (fun x ↦ TotalSpace.mk' F_W (E := W) x (cov s x (A.anchor x (a x)))) := by
  have h1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F_W)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F_W) (E := fun y ↦ TangentSpace I y →L[ℝ] W y) x
        (cov s x)) Set.univ := by
    have hs : ContMDiffOn I (I.prod 𝓘(ℝ, F_W)) ((∞ : ℕ∞ω) + 1) (T% (s : ∀ x, W x)) Set.univ := by
      simpa using s.contMDiff.contMDiffOn
    have hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
    exact hcov.contMDiff.contMDiff hs
  exact (contMDiffOn_univ.1 h1).clm_bundle_apply (A.anchor.contMDiff.clm_bundle_apply a.contMDiff)

private def anchorNabla (A : LieAlgebroid I F₁ V₁)
    (cov : CovariantDerivative I F_W W) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F_W, W⟯ where
  toFun a :=
    { toFun s := ⟨fun x ↦ cov s x (A.anchor x (a x)), contMDiff_covDeriv_anchor A cov a s⟩
      map_add' s₁ s₂ := ContMDiffSection.ext fun x ↦ by
        have h1 : MDiffAt (T% (s₁ : ∀ y, W y)) x := s₁.contMDiff.mdifferentiableAt (by simp)
        have h2 : MDiffAt (T% (s₂ : ∀ y, W y)) x := s₂.contMDiff.mdifferentiableAt (by simp)
        change cov (fun y ↦ s₁ y + s₂ y) x (A.anchor x (a x)) =
          cov s₁ x (A.anchor x (a x)) + cov s₂ x (A.anchor x (a x))
        rw [show (fun y ↦ s₁ y + s₂ y) = (s₁ : ∀ y, W y) + (s₂ : ∀ y, W y) from rfl,
          cov.isCovariantDerivativeOnUniv.add h1 h2, _root_.add_apply]
      map_smul' c s := ContMDiffSection.ext fun x ↦ by
        have hs : MDiffAt (T% (s : ∀ y, W y)) x := s.contMDiff.mdifferentiableAt (by simp)
        change cov (fun y ↦ c • s y) x (A.anchor x (a x)) = c • cov s x (A.anchor x (a x))
        rw [show (fun y ↦ c • s y) = c • (s : ∀ y, W y) from rfl,
          cov.isCovariantDerivativeOnUniv.smul_const c hs, _root_.smul_apply] }
  map_add' a₁ a₂ := LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ by
    change cov s x (A.anchor x (a₁ x + a₂ x)) =
      cov s x (A.anchor x (a₁ x)) + cov s x (A.anchor x (a₂ x))
    rw [map_add, map_add]
  map_smul' f a := LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ContMDiffSection.coeFn_mk,
      ContMDiffSection.smul_apply, RingHom.id_apply, map_smul]

/-- The `A`-connection on `W → M` obtained by pulling back a smooth `TM`-connection `cov` along
the anchor `ρ : V₁ → TM`: `(A.anchorConnection cov).nabla a s x = cov s x (A.anchor x (a x))`. -/
def anchorConnection (A : LieAlgebroid I F₁ V₁)
    (cov : CovariantDerivative I F_W W) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    A.Connection F_W W where
  nabla := anchorNabla A cov
  nabla_smul a f s := ContMDiffSection.ext fun x ↦ by
    have hs : MDiffAt (T% (s : ∀ y, W y)) x := s.contMDiff.mdifferentiableAt (by simp)
    have hf : MDiffAt (f : M → ℝ) x := f.contMDiff.mdifferentiableAt (by simp)
    have hfs : (⇑(f • s) : ∀ y, W y) = (f : M → ℝ) • (s : ∀ y, W y) :=
      funext (ContMDiffSection.smul_apply f s)
    simp only [anchorNabla, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coeFn_mk,
      ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply, A.anchorDeriv_apply]
    rw [hfs, cov.isCovariantDerivativeOnUniv.leibniz hs hf]
    simp [mvfderiv]

/-- Pointwise evaluation formula for the anchor-pullback `A`-connection `A.anchorConnection cov`. -/
@[simp]
theorem anchorConnection_nabla_apply (A : LieAlgebroid I F₁ V₁)
    (cov : CovariantDerivative I F_W W) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (s : Cₛ^∞⟮I; F_W, W⟯) (x : M) :
    (A.anchorConnection cov).nabla a s x = cov s x (A.anchor x (a x)) := (rfl)

end AnchorPullback

section BasicConn

variable [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]

private def basicNabla (A : LieAlgebroid I F₁ V₁)
    (cov : CovariantDerivative I F₁ V₁) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₁, V₁⟯ where
  toFun a :=
    { toFun u := (A.anchorConnection cov).nabla u a + A.bracket a u
      map_add' u₁ u₂ := by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' c u := by
        have hc : (A.anchorConnection cov).nabla (c • u) a =
            c • (A.anchorConnection cov).nabla u a := by
          ext x; simp
        simp only [hc, map_smul, RingHom.id_apply, smul_add] }
  map_add' a₁ a₂ := LinearMap.ext fun u ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    abel
  map_smul' f a := LinearMap.ext fun u ↦ by
    change (A.anchorConnection cov).nabla u (f • a) + A.bracket (f • a) u =
      f • ((A.anchorConnection cov).nabla u a + A.bracket a u)
    rw [(A.anchorConnection cov).nabla_smul u f a, A.bracket_smul_left f a u, smul_add]
    abel

/-- The basic `A`-connection on `V₁ → M` induced by a smooth `TM`-connection `cov`, defined by
`∇̄_a u = ∇_{ρ(u)} a + [a, u]`. -/
def basicConnection (A : LieAlgebroid I F₁ V₁)
    (cov : CovariantDerivative I F₁ V₁) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    A.Connection F₁ V₁ where
  nabla := basicNabla A cov
  nabla_smul a f u := by
    change (A.anchorConnection cov).nabla (f • u) a + A.bracket a (f • u) =
      f • ((A.anchorConnection cov).nabla u a + A.bracket a u) + A.anchorDeriv a f • u
    rw [map_smul, LinearMap.smul_apply, A.bracket_smul_right a u f, smul_add]
    abel

/-- Pointwise evaluation formula for the basic `A`-connection `A.basicConnection cov`. -/
@[simp]
theorem basicConnection_nabla_apply (A : LieAlgebroid I F₁ V₁)
    (cov : CovariantDerivative I F₁ V₁) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (a u : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    (A.basicConnection cov).nabla a u x = cov a x (A.anchor x (u x)) + A.bracket a u x := (rfl)

/-- For a torsion-free `TM`-connection `cov` on the tangent bundle of a finite-dimensional manifold,
the basic connection of the tangent Lie algebroid coincides with `cov` itself. -/
theorem basicConnection_tangent_eq_of_isTorsionFree [FiniteDimensional ℝ E]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (ht : cov.IsTorsionFree) :
    (LieAlgebroid.tangent I M).basicConnection cov =
      (LieAlgebroid.tangent I M).anchorConnection cov := by
  ext X Y x
  rw [basicConnection_nabla_apply, anchorConnection_nabla_apply, tangent_anchor_apply,
    tangent_anchor_apply, tangent_bracket_apply]
  have hX : MDiffAt (T% (X : ∀ y, TangentSpace I y)) x := X.contMDiff.mdifferentiableAt (by simp)
  have hY : MDiffAt (T% (Y : ∀ y, TangentSpace I y)) x := Y.contMDiff.mdifferentiableAt (by simp)
  have htor := (CovariantDerivative.isTorsionFree_iff cov).1 ht hX hY
  rw [← htor, add_sub_cancel]

/-- On any smooth finite-dimensional Riemannian manifold `(M, g)`, the basic connection of the
tangent Lie algebroid associated with the Levi–Civita connection coincides with the Levi–Civita
connection itself. -/
theorem basicConnection_tangent_leviCivita [FiniteDimensional ℝ E]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    (LieAlgebroid.tangent I M).basicConnection (CovariantDerivative.leviCivitaConnection I M) =
      (LieAlgebroid.tangent I M).anchorConnection
        (CovariantDerivative.leviCivitaConnection I M) := by
  have ht : (CovariantDerivative.leviCivitaConnection I M).IsTorsionFree := by
    rw [CovariantDerivative.isTorsionFree_iff_torsion_eq_zero]
    exact (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I).torsion
  exact basicConnection_tangent_eq_of_isTorsionFree _ ht

end BasicConn

end AnchorAndBasic

/-! ### Dual Lie algebroid connections -/

section DualConnection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F_W : Type*} [NormedAddCommGroup F_W] [NormedSpace ℝ F_W] [FiniteDimensional ℝ F_W]
  {W : M → Type*} [TopologicalSpace (TotalSpace F_W W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F_W W] [VectorBundle ℝ F_W W]
  [ContMDiffVectorBundle ∞ F_W W I]

private def pairingFun (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (u : Cₛ^∞⟮I; F_W, W⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ p x (u x), by
    have h := p.contMDiff.clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) u.contMDiff
    intro x
    simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      (contMDiffAt_totalSpace_iff.1 (h x)).2⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F_W]
  [ContMDiffVectorBundle ∞ F_W W I] in
private theorem pairingFun_apply (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (u : Cₛ^∞⟮I; F_W, W⟯) (x : M) : pairingFun p u x = p x (u x) := (rfl)

private def dualScalarEval {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (u : Cₛ^∞⟮I; F_W, W⟯) : C^∞⟮I, M; ℝ⟯ :=
  A.anchorDeriv a (pairingFun p u) - pairingFun p (conn.nabla a u)

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F_W]
  [ContMDiffVectorBundle ∞ F_W W I] in
private theorem dualScalarEval_apply {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (u : Cₛ^∞⟮I; F_W, W⟯) (x : M) :
    dualScalarEval conn a p u x =
      mvfderiv I (fun y ↦ p y (u y)) x (A.anchor x (a x)) - p x (conn.nabla a u x) := by
  simp only [dualScalarEval, ContMDiffMap.coe_sub, Pi.sub_apply, A.anchorDeriv_apply,
    pairingFun_apply]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F_W]
  [ContMDiffVectorBundle ∞ F_W W I] in
private theorem dualScalarEval_add {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (u₁ u₂ : Cₛ^∞⟮I; F_W, W⟯) :
    dualScalarEval conn a p (u₁ + u₂) =
      dualScalarEval conn a p u₁ + dualScalarEval conn a p u₂ := by
  have hpair : pairingFun p (u₁ + u₂) = pairingFun p u₁ + pairingFun p u₂ := by
    ext x
    simp only [pairingFun_apply, ContMDiffSection.coe_add, Pi.add_apply, map_add,
      ContMDiffMap.coe_add]
  have hpair2 : pairingFun p (conn.nabla a (u₁ + u₂)) =
      pairingFun p (conn.nabla a u₁) + pairingFun p (conn.nabla a u₂) := by
    ext x
    simp only [pairingFun_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffMap.coe_add]
  simp only [dualScalarEval, hpair, hpair2, A.anchorDeriv_add_right]
  abel

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F_W]
  [ContMDiffVectorBundle ∞ F_W W I] in
private theorem dualScalarEval_smul {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (f : C^∞⟮I, M; ℝ⟯) (u : Cₛ^∞⟮I; F_W, W⟯) :
    dualScalarEval conn a p (f • u) = f * dualScalarEval conn a p u := by
  have hpair : pairingFun p (f • u) = f * pairingFun p u := by
    ext x
    simp only [pairingFun_apply, ContMDiffSection.smul_apply, map_smul, smul_eq_mul,
      ContMDiffMap.coe_mul, Pi.mul_apply]
  have hpair2 : pairingFun p (conn.nabla a (f • u)) =
      f * pairingFun p (conn.nabla a u) + A.anchorDeriv a f * pairingFun p u := by
    ext x
    simp only [pairingFun_apply, conn.nabla_smul, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.smul_apply, map_add, map_smul, smul_eq_mul, ContMDiffMap.coe_add,
      ContMDiffMap.coe_mul, Pi.mul_apply]
  simp only [dualScalarEval, hpair, hpair2, A.anchorDeriv_mul_right]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F_W]
  [ContMDiffVectorBundle ∞ F_W W I] in
private theorem contMDiffSection_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; F_W, W⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  rw [← ContMDiffSection.evalLinearMap_apply (I := I) (F := F_W) (n := ∞) (V := W) x (∑ i ∈ s, f i),
    map_sum]
  simp only [ContMDiffSection.evalLinearMap_apply]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiffMap_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → C^∞⟮I, M; ℝ⟯) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ContMDiffMap.coe_add, Pi.add_apply, ih]

private theorem dualScalarEval_zero_of_apply_eq_zero {A : LieAlgebroid I F₁ V₁}
    (conn : A.Connection F_W W) (a : Cₛ^∞⟮I; F₁, V₁⟯)
    (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (u : Cₛ^∞⟮I; F_W, W⟯) {x : M} (hux : u x = 0) :
    dualScalarEval conn a p u x = 0 := by
  let e := trivializationAt F_W W x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F_W W x
  obtain ⟨ρ, hρsupp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hx)).mem_iff.mp
      (e.open_baseSet.mem_nhds hx)
  obtain ⟨u₀, hu₀, hu₀open, hxu₀⟩ :=
    mem_nhds_iff.mp (ρ.eventuallyEq_one.and (e.open_baseSet.mem_nhds hx))
  obtain ⟨τ, hτsupp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hu₀open.mem_nhds hxu₀)).mem_iff.mp
      (hu₀open.mem_nhds hxu₀)
  let b := Module.finBasis ℝ F_W
  let s_loc (j : Fin (Module.finrank ℝ F_W)) : Cₛ^∞⟮I; F_W, W⟯ :=
    ⟨(ρ : M → ℝ) • e.localFrame b j,
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρsupp
        (e.contMDiffOn_localFrame_baseSet ∞ b j)⟩
  let c_loc (j : Fin (Module.finrank ℝ F_W)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ τ y * b.coord j (e.continuousLinearMapAt ℝ y (u y)), by
      have hsec : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
            (b.coord j (e.continuousLinearMapAt ℝ y (u y)))) u₀ := by
        intro y hy
        have hye : y ∈ e.baseSet := (hu₀ hy).2
        have hcoord : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            ((LinearMap.piApply (e.localFrameCoeff I b j)) (u : ∀ z, W z)) y :=
          contMDiffAt_localFrameCoeff b hye (u.contMDiff y) j
        have hcoord' : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞
            (fun z ↦ b.coord j (e.continuousLinearMapAt ℝ z (u z))) u₀ y :=
          hcoord.contMDiffWithinAt.congr
            (fun z hz ↦ by
              have hze : z ∈ e.baseSet := (hu₀ hz).2
              simp [e.localFrameCoeff_eq_coeff hze,
                e.coe_linearMapAt_of_mem hze, Module.Basis.coord_apply])
            (by
              simp [e.localFrameCoeff_eq_coeff hye,
                e.coe_linearMapAt_of_mem hye, Module.Basis.coord_apply])
        rw [contMDiffWithinAt_totalSpace_iff]
        exact ⟨contMDiffWithinAt_id, by
          simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using hcoord'⟩
      have hmul := τ.contMDiff.contMDiffOn.smul_section_of_tsupport hu₀open hτsupp hsec
      intro y
      simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, Pi.smul_apply,
        smul_eq_mul] using (contMDiffAt_totalSpace_iff.1 (hmul y)).2⟩
  let τFun : C^∞⟮I, M; ℝ⟯ := ⟨(τ : M → ℝ), τ.contMDiff⟩
  have hτu : τFun • u = ∑ j, c_loc j • s_loc j := by
    refine ContMDiffSection.ext fun y ↦ ?_
    rw [ContMDiffSection.smul_apply, contMDiffSection_sum_apply]
    by_cases hy : y ∈ tsupport (τ : M → ℝ)
    · have hyu₀ : y ∈ u₀ := hτsupp hy
      have hρy : ρ y = 1 := (hu₀ hyu₀).1
      have hye : y ∈ e.baseSet := (hu₀ hyu₀).2
      have hrepr := b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hye (u y)
      change τ y • u y = _
      rw [hrepr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContMDiffSection.smul_apply]
      change τ y • (b.repr (e.continuousLinearMapAt ℝ y (u y)) j • e.localFrame b j y) =
        (τ y * b.coord j (e.continuousLinearMapAt ℝ y (u y))) • (ρ y • e.localFrame b j y)
      rw [hρy, one_smul, Module.Basis.coord_apply, mul_smul]
    · have hτy : τ y = 0 := image_eq_zero_of_notMem_tsupport hy
      change τ y • u y = _
      rw [hτy, zero_smul]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ContMDiffSection.smul_apply]
      change (τ y * b.coord j (e.continuousLinearMapAt ℝ y (u y))) • (ρ y • e.localFrame b j y) = 0
      rw [hτy, zero_mul, zero_smul]
  have heval := congrArg (fun s ↦ dualScalarEval conn a p s x) hτu
  rw [dualScalarEval_smul, ContMDiffMap.coe_mul, Pi.mul_apply] at heval
  have hτx : τ x = 1 := τ.eventuallyEq_one.self_of_nhds
  change τ x * dualScalarEval conn a p u x = _ at heval
  rw [hτx, one_mul] at heval
  rw [heval]
  have hsum : dualScalarEval conn a p (∑ j, c_loc j • s_loc j) =
      ∑ j, c_loc j * dualScalarEval conn a p (s_loc j) := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ F_W))) using Finset.cons_induction with
    | empty =>
      ext y
      simp only [Finset.sum_empty, dualScalarEval_apply, ContMDiffSection.coe_zero,
        Pi.zero_apply, map_zero, ContMDiffMap.coe_zero]
      simp [mvfderiv_const]
    | cons j s hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons, dualScalarEval_add, dualScalarEval_smul, ih]
  rw [hsum, contMDiffMap_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change (τ x * b.coord j (e.continuousLinearMapAt ℝ x (u x))) *
    dualScalarEval conn a p (s_loc j) x = 0
  rw [hux, map_zero, map_zero, mul_zero, zero_mul]

private def dualAtPoint {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯) (x : M) :
    W x →L[ℝ] ℝ :=
  let e := trivializationAt F_W W x
  let b := Module.finBasis ℝ F_W
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F_W W x
  let ρ := (SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hx)).mem_iff.mp
    (e.open_baseSet.mem_nhds hx) |>.choose
  have hρsupp : tsupport (ρ : M → ℝ) ⊆ e.baseSet :=
    ((SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hx)).mem_iff.mp
      (e.open_baseSet.mem_nhds hx)).choose_spec.1
  let s_loc (j : Fin (Module.finrank ℝ F_W)) : Cₛ^∞⟮I; F_W, W⟯ :=
    ⟨(ρ : M → ℝ) • e.localFrame b j,
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρsupp
        (e.contMDiffOn_localFrame_baseSet ∞ b j)⟩
  ∑ j, (dualScalarEval conn a p (s_loc j) x) •
    ((b.coord j).toContinuousLinearMap.comp (e.continuousLinearMapAt ℝ x))

private theorem dualAtPoint_apply_section {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯)
    (u : Cₛ^∞⟮I; F_W, W⟯) (x : M) :
    dualAtPoint conn a p x (u x) = dualScalarEval conn a p u x := by
  let e := trivializationAt F_W W x
  let b := Module.finBasis ℝ F_W
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F_W W x
  let h := (SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hx)).mem_iff.mp
    (e.open_baseSet.mem_nhds hx)
  let ρ := h.choose
  have hρsupp : tsupport (ρ : M → ℝ) ⊆ e.baseSet := h.choose_spec.1
  have hρx : ρ x = 1 := ρ.eventuallyEq_one.self_of_nhds
  let s_loc (j : Fin (Module.finrank ℝ F_W)) : Cₛ^∞⟮I; F_W, W⟯ :=
    ⟨(ρ : M → ℝ) • e.localFrame b j,
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρsupp
        (e.contMDiffOn_localFrame_baseSet ∞ b j)⟩
  let constFun (c : ℝ) : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const c
  let w : Cₛ^∞⟮I; F_W, W⟯ :=
    u - ∑ j, constFun (b.coord j (e.continuousLinearMapAt ℝ x (u x))) • s_loc j
  have hwx : w x = 0 := by
    simp only [w, ContMDiffSection.coe_sub, Pi.sub_apply, contMDiffSection_sum_apply]
    have hsum_x :
        (∑ j, (constFun (b.coord j (e.continuousLinearMapAt ℝ x (u x))) • s_loc j) x) =
        ∑ j, b.repr (e.continuousLinearMapAt ℝ x (u x)) j • e.localFrame b j x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContMDiffSection.smul_apply]
      change (b.coord j (e.continuousLinearMapAt ℝ x (u x))) • (ρ x • e.localFrame b j x) = _
      rw [hρx, one_smul, Module.Basis.coord_apply]
    rw [hsum_x, sub_eq_zero]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hx (u x)
  have h0 := dualScalarEval_zero_of_apply_eq_zero conn a p w hwx
  have hsub : dualScalarEval conn a p w =
      dualScalarEval conn a p u -
        ∑ j, constFun (b.coord j (e.continuousLinearMapAt ℝ x (u x))) *
          dualScalarEval conn a p (s_loc j) := by
    have hadd := dualScalarEval_add conn a p w
      (∑ j, constFun (b.coord j (e.continuousLinearMapAt ℝ x (u x))) • s_loc j)
    rw [sub_add_cancel] at hadd
    have hsum : dualScalarEval conn a p
        (∑ j, constFun (b.coord j (e.continuousLinearMapAt ℝ x (u x))) • s_loc j) =
        ∑ j, constFun (b.coord j (e.continuousLinearMapAt ℝ x (u x))) *
          dualScalarEval conn a p (s_loc j) := by
      induction (Finset.univ : Finset (Fin (Module.finrank ℝ F_W))) using Finset.cons_induction with
      | empty =>
        ext y
        simp only [Finset.sum_empty, dualScalarEval_apply, ContMDiffSection.coe_zero,
          Pi.zero_apply, map_zero, ContMDiffMap.coe_zero]
        simp [mvfderiv_const]
      | cons j s hj ih =>
        rw [Finset.sum_cons, Finset.sum_cons, dualScalarEval_add, dualScalarEval_smul, ih]
    rw [hsum] at hadd
    exact eq_sub_of_add_eq hadd.symm
  have h0' := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) hsub
  rw [h0, ContMDiffMap.coe_sub, Pi.sub_apply, contMDiffMap_sum_apply] at h0'
  have hsum_val :
      (∑ j, (constFun (b.coord j (e.continuousLinearMapAt ℝ x (u x))) *
        dualScalarEval conn a p (s_loc j)) x) =
      ∑ j, b.coord j (e.continuousLinearMapAt ℝ x (u x)) *
        dualScalarEval conn a p (s_loc j) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContMDiffMap.coe_mul, Pi.mul_apply]
    rfl
  rw [hsum_val] at h0'
  have heq : dualScalarEval conn a p u x =
      ∑ j, b.coord j (e.continuousLinearMapAt ℝ x (u x)) *
        dualScalarEval conn a p (s_loc j) x := by
    linarith [h0']
  rw [heq]
  simp only [dualAtPoint, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap']
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem contMDiff_dualAtPoint {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, F_W →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F_W →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] ℝ) x
        (dualAtPoint conn a p x)) := by
  rw [TauCeti.Manifold.contMDiff_hom_iff (G := ℝ) (W := Bundle.Trivial M ℝ)]
  intro s hs
  let u : Cₛ^∞⟮I; F_W, W⟯ := ⟨s, hs⟩
  have heq : (fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (dualAtPoint conn a p x (s x))) =
      fun x ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (dualScalarEval conn a p u x) := by
    funext x
    congr 1
    exact dualAtPoint_apply_section conn a p u x
  rw [heq]
  intro x
  rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, by
    simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
      (dualScalarEval conn a p u).contMDiff x⟩

omit [FiniteDimensional ℝ F_W] in
private theorem ext_dual_apply_section
    {φ₁ φ₂ : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯}
    (h : ∀ (u : Cₛ^∞⟮I; F_W, W⟯) (x : M), φ₁ x (u x) = φ₂ x (u x)) : φ₁ = φ₂ := by
  refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F_W ∞ v
  simpa [hsx] using h ⟨s, hs⟩ x

private def dualNabla {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W) :
    Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯ →ₗ[ℝ]
        Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯ where
  toFun a :=
    { toFun p := ⟨dualAtPoint conn a p, contMDiff_dualAtPoint conn a p⟩
      map_add' p₁ p₂ := ext_dual_apply_section fun u x ↦ by
        simp only [ContMDiffSection.coe_add, Pi.add_apply, _root_.add_apply,
          ContMDiffSection.coeFn_mk, dualAtPoint_apply_section, dualScalarEval_apply]
        have h1 : MDiffAt (fun y ↦ p₁ y (u y)) x :=
          (pairingFun p₁ u).contMDiff.mdifferentiableAt (by simp)
        have h2 : MDiffAt (fun y ↦ p₂ y (u y)) x :=
          (pairingFun p₂ u).contMDiff.mdifferentiableAt (by simp)
        have hsum : (fun y ↦ p₁ y (u y) + p₂ y (u y)) =
            (fun y ↦ p₁ y (u y)) + fun y ↦ p₂ y (u y) := rfl
        rw [hsum, mvfderiv_add h1 h2, _root_.add_apply]
        ring
      map_smul' c p := ext_dual_apply_section fun u x ↦ by
        simp only [ContMDiffSection.coe_smul, Pi.smul_apply, _root_.smul_apply,
          RingHom.id_apply, ContMDiffSection.coeFn_mk, dualAtPoint_apply_section,
          dualScalarEval_apply, smul_eq_mul]
        have hsm : (fun y ↦ c * p y (u y)) = c • fun y ↦ p y (u y) := rfl
        rw [hsm, mvfderiv_const_smul_field, _root_.smul_apply, smul_eq_mul]
        ring }
  map_add' a₁ a₂ := LinearMap.ext fun p ↦ ext_dual_apply_section fun u x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ContMDiffSection.coe_add,
      Pi.add_apply, _root_.add_apply, ContMDiffSection.coeFn_mk,
      dualAtPoint_apply_section, dualScalarEval_apply, map_add]
    ring
  map_smul' f a := LinearMap.ext fun p ↦ ext_dual_apply_section fun u x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ContMDiffSection.smul_apply,
      _root_.smul_apply, ContMDiffSection.coeFn_mk, dualAtPoint_apply_section,
      dualScalarEval_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- The dual `A`-connection `conn.dualConnection` on the dual bundle `W* → M`, uniquely determined
by the pairing Leibniz identity
`⟨(∇*_a p)(x), u(x)⟩ = ρ(a)(⟨p, u⟩)(x) - ⟨p(x), (∇_a u)(x)⟩`. -/
def Connection.dualConnection {A : LieAlgebroid I F₁ V₁} (conn : A.Connection F_W W) :
    A.Connection (F_W →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] ℝ) where
  nabla := dualNabla conn
  nabla_smul a f p := ext_dual_apply_section fun u x ↦ by
    simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      dualNabla, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coeFn_mk,
      dualAtPoint_apply_section, dualScalarEval_apply, A.anchorDeriv_apply]
    have hmul : (fun y ↦ f y * p y (u y)) = (f : M → ℝ) * fun y ↦ p y (u y) := rfl
    have hf : MDiffAt (f : M → ℝ) x := f.contMDiff.mdifferentiableAt (by simp)
    have hpu : MDiffAt (fun y ↦ p y (u y)) x :=
      (pairingFun p u).contMDiff.mdifferentiableAt (by simp)
    rw [hmul, mvfderiv_mul hf hpu]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring

/-- Evaluation formula for the dual `A`-connection `conn.dualConnection` paired with any smooth
section `u : Γ(W)`. -/
@[simp]
theorem Connection.dualConnection_nabla_apply {A : LieAlgebroid I F₁ V₁}
    (conn : A.Connection F_W W) (a : Cₛ^∞⟮I; F₁, V₁⟯)
    (p : Cₛ^∞⟮I; F_W →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] ℝ⟯) (u : Cₛ^∞⟮I; F_W, W⟯) (x : M) :
    conn.dualConnection.nabla a p x (u x) =
      mvfderiv I (fun y ↦ p y (u y)) x (A.anchor x (a x)) - p x (conn.nabla a u x) :=
  (dualAtPoint_apply_section conn a p u x).trans (dualScalarEval_apply conn a p u x)

/-- The dual basic `A`-connection `∇̄*` on `V₁* → M` induced by a smooth `TM`-connection `cov` on
`V₁ → M`. -/
def basicDualConnection [FiniteDimensional ℝ F₁] [∀ x, IsTopologicalAddGroup (V₁ x)]
    [∀ x, ContinuousSMul ℝ (V₁ x)] [ContMDiffVectorBundle ∞ F₁ V₁ I]
    (A : LieAlgebroid I F₁ V₁) (cov : CovariantDerivative I F₁ V₁)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    A.Connection (F₁ →L[ℝ] ℝ) (fun x ↦ V₁ x →L[ℝ] ℝ) :=
  (A.basicConnection cov).dualConnection

/-- Evaluation formula for the dual basic `A`-connection `A.basicDualConnection cov` paired with a
smooth section `u : Γ(V₁)`. -/
@[simp]
theorem basicDualConnection_nabla_apply [FiniteDimensional ℝ F₁]
    [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    (A : LieAlgebroid I F₁ V₁) (cov : CovariantDerivative I F₁ V₁)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (a : Cₛ^∞⟮I; F₁, V₁⟯)
    (p : Cₛ^∞⟮I; F₁ →L[ℝ] ℝ, fun x ↦ V₁ x →L[ℝ] ℝ⟯) (u : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    (A.basicDualConnection cov).nabla a p x (u x) =
      mvfderiv I (fun y ↦ p y (u y)) x (A.anchor x (a x)) -
        p x (cov a x (A.anchor x (u x)) + A.bracket a u x) :=
  (A.basicConnection cov).dualConnection_nabla_apply a p u x

end DualConnection

/-! ### Lie algebras as Lie algebroids over a point -/

section LieAlgebraAlgebroid

/-- A real normed Lie algebra `𝔤` viewed as a Lie algebroid over the zero-dimensional point
manifold `Fin 0 → ℝ`, with zero anchor and the pointwise Lie bracket. -/
def lieAlgebraAlgebroid (𝔤 : Type*) [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤] :
    LieAlgebroid 𝓘(ℝ, Fin 0 → ℝ) 𝔤 (Bundle.Trivial (Fin 0 → ℝ) 𝔤) where
  anchor := 0
  bracket := LinearMap.mk₂ ℝ
    (fun ξ η ↦ ⟨fun x ↦ ⁅(ξ x : 𝔤), (η x : 𝔤)⁆, by
      intro x
      rw [contMDiffAt_section_iff]
      simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
        contMDiffAt_const (c := ⁅(ξ 0 : 𝔤), (η 0 : 𝔤)⁆) |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by rw [Subsingleton.elim y 0])⟩)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ add_lie _ _ _)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ smul_lie _ _ _)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ lie_add _ _ _)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ lie_smul _ _ _)
  bracket_self _ := ContMDiffSection.ext fun _ ↦ lie_self _
  bracket_bracket _ _ _ := ContMDiffSection.ext fun _ ↦ leibniz_lie _ _ _
  bracket_smul_apply a b f x := by
    simp only [LinearMap.mk₂_apply, ContMDiffSection.coeFn_mk, ContMDiffSection.smul_apply,
      ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply, map_zero, zero_smul, add_zero]
    exact lie_smul (f x) (a x) (b x)

/-- The anchor of a Lie algebra algebroid vanishes identically. -/
@[simp]
theorem lieAlgebraAlgebroid_anchor (𝔤 : Type*)
    [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤] :
    (lieAlgebraAlgebroid 𝔤).anchor = 0 := (rfl)

/-- The section bracket of `lieAlgebraAlgebroid 𝔤` is the pointwise Lie bracket in `𝔤`. -/
@[simp]
theorem lieAlgebraAlgebroid_bracket_apply (𝔤 : Type*)
    [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
    (ξ η : Cₛ^∞⟮𝓘(ℝ, Fin 0 → ℝ); 𝔤, Bundle.Trivial (Fin 0 → ℝ) 𝔤⟯) (x : Fin 0 → ℝ) :
    (lieAlgebraAlgebroid 𝔤).bracket ξ η x = ⁅(ξ x : 𝔤), (η x : 𝔤)⁆ := (rfl)

end LieAlgebraAlgebroid

/-! ### Concrete geometric witnesses -/

section Witnesses

/-- A concrete non-abelian witness: `ℝ³` with the cross-product Lie bracket defines a
`lieAlgebraAlgebroid` whose bracket on standard basis sections `e₀, e₁` is nonzero (`e₂`). -/
theorem lieAlgebraAlgebroid_cross_bracket_ne_zero :
    let _ : LieRing (Fin 3 → ℝ) :=
      { bracket := fun u v ↦ crossProduct u v
        add_lie := fun u v w ↦ by simp
        lie_add := fun u v w ↦ by simp
        lie_self := cross_self
        leibniz_lie := fun u v w ↦ by
          simpa [add_comm] using leibniz_cross u v w }
    let _ : PaperLib.NormedLieRing (Fin 3 → ℝ) :=
      { exists_norm_lie_le :=
          PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional
            (crossProduct (R := ℝ)) }
    let _ : PaperLib.NormedLieAlgebra ℝ (Fin 3 → ℝ) :=
      { lie_smul := fun c u v ↦ map_smul (crossProduct u) c v }
    let A := lieAlgebraAlgebroid (Fin 3 → ℝ)
    let e0 : Cₛ^∞⟮𝓘(ℝ, Fin 0 → ℝ); Fin 3 → ℝ, Bundle.Trivial (Fin 0 → ℝ) (Fin 3 → ℝ)⟯ :=
      PaperLib.InfinitesimalAction.constSection 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) ![1, 0, 0]
    let e1 : Cₛ^∞⟮𝓘(ℝ, Fin 0 → ℝ); Fin 3 → ℝ, Bundle.Trivial (Fin 0 → ℝ) (Fin 3 → ℝ)⟯ :=
      PaperLib.InfinitesimalAction.constSection 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) ![0, 1, 0]
    A.bracket e0 e1 0 ≠ 0 := by
  intro _ _ _ A e0 e1 h
  rw [lieAlgebraAlgebroid_bracket_apply, PaperLib.InfinitesimalAction.constSection_apply,
    PaperLib.InfinitesimalAction.constSection_apply] at h
  have h2 := congrFun h 2
  change crossProduct (![1, 0, 0] : Fin 3 → ℝ) (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 at h2
  norm_num [crossProduct] at h2

end Witnesses

end TauCeti.LieAlgebroid

end
