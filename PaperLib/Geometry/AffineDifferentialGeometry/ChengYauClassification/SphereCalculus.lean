module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Riemannian Calculus, Curvature, and Bochner Identities for Hyperbolic Affine Spheres

Smoothness of the Blaschke metric, Levi-Civita midpoint decomposition of the primal and dual
Blaschke connections, the Pick tensor and its apolarity/Codazzi symmetries, Calabi's Ricci
curvature lower bound `Ric^g ≥ -(n - 1) λ g`, exact Hessian/Laplacian/Bochner identities for
ambient linear functionals, and the traceless Pick inequality.

## Main declarations

- `TauCeti.IsHyperbolicAffineSphere.isContMDiffRiemannianBundle`: smoothness of the metric.
- `TauCeti.IsHyperbolicAffineSphere.pickTensor`: the canonical Pick `(1, 2)`-tensor `A = ∇ - ∇^g`.
- `TauCeti.IsHyperbolicAffineSphere.hessian_comp_imm`,
  `TauCeti.IsHyperbolicAffineSphere.laplaceBeltrami_comp_imm`: Hessian and Laplacian of `φ ∘ f`.
- `TauCeti.IsHyperbolicAffineSphere.curvatureTensor_leviCivita`,
  `TauCeti.IsHyperbolicAffineSphere.codazzi_pickTensor`,
  `TauCeti.IsHyperbolicAffineSphere.ricciTensor_eq`,
  `TauCeti.IsHyperbolicAffineSphere.ricciTensor_ge`: curvature, Codazzi, and Ricci lower bound.
- `TauCeti.IsHyperbolicAffineSphere.laplaceBeltrami_norm_sq_mgradient_comp_imm`: exact Bochner
  identity for linear functionals `φ ∘ f`.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set Topology VectorField
open scoped Bundle ContDiff Manifold

namespace TauCeti

section SmoothnessAndConnections

variable {n : ℕ} {M V : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- The Blaschke Riemannian metric of a hyperbolic affine sphere is smooth (`C^∞`). -/
theorem IsHyperbolicAffineSphere.isContMDiffRiemannianBundle
    (hS : IsHyperbolicAffineSphere n f ν lam) :
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ev : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ (StrongDual ℝ V)
  let g : Π x : M, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
    fun x ↦ -(ev.bilinearComp (mvfderiv (𝓡 n) ν x) (mvfderiv (𝓡 n) f x))
  refine ⟨g, ?_, fun x v w ↦ ?_⟩
  · have hν : ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, StrongDual ℝ V) ∞
        (fun p : TotalSpace E (TangentSpace (𝓡 n)) ↦ mvfderiv (𝓡 n) ν p.proj p.2) :=
      hS.contMDiff_conormal.contMDiff_mvfderiv_apply (by simp)
    have hf : ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞
        (fun p : TotalSpace E (TangentSpace (𝓡 n)) ↦ mvfderiv (𝓡 n) f p.proj p.2) :=
      hS.contMDiff_imm.contMDiff_mvfderiv_apply (by simp)
    rw [contMDiff_hom_bundle_iff (IB := 𝓡 n) (n := ∞) (F₁ := E) (F₂ := E →L[ℝ] ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := fun x ↦ TangentSpace (𝓡 n) x →L[ℝ] ℝ) g]
    have hcur : ContMDiff (((𝓡 n).prod 𝓘(ℝ, E)).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : TotalSpace E (TangentSpace (𝓡 n)) × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ) q.2
          (-((ev (mvfderiv (𝓡 n) ν q.1.proj q.1.2)).comp (mvfderiv (𝓡 n) f q.2)))) := by
      rw [contMDiff_hom_bundle_prod_iff (IP := (𝓡 n).prod 𝓘(ℝ, E)) (IB := 𝓡 n) (n := ∞)
        (F₁ := E) (F₂ := ℝ) (E₁ := TangentSpace (𝓡 n)) (E₂ := Bundle.Trivial M ℝ)]
      have heval : ContMDiff (((𝓡 n).prod 𝓘(ℝ, E)).prod ((𝓡 n).prod 𝓘(ℝ, E)))
          𝓘(ℝ, ℝ) ∞
          (fun p : TotalSpace E (TangentSpace (𝓡 n)) ×
              TotalSpace E (TangentSpace (𝓡 n)) ↦
            -((ev (mvfderiv (𝓡 n) ν p.1.proj p.1.2))
              (mvfderiv (𝓡 n) f p.2.proj p.2.2))) := by
        have h1 : ContMDiff (((𝓡 n).prod 𝓘(ℝ, E)).prod ((𝓡 n).prod 𝓘(ℝ, E)))
            𝓘(ℝ, StrongDual ℝ V × V) ∞
            (fun p : TotalSpace E (TangentSpace (𝓡 n)) ×
                TotalSpace E (TangentSpace (𝓡 n)) ↦
              (mvfderiv (𝓡 n) ν p.1.proj p.1.2, mvfderiv (𝓡 n) f p.2.proj p.2.2)) :=
          (hν.comp contMDiff_fst).prodMk_space (hf.comp contMDiff_snd)
        have hbil : ContDiff ℝ ∞ (fun q : StrongDual ℝ V × V ↦ -(ev q.1 q.2)) :=
          (ev.isBoundedBilinearMap.contDiff).neg
        exact hbil.contMDiff.comp h1
      have hproj : ContMDiff (((𝓡 n).prod 𝓘(ℝ, E)).prod ((𝓡 n).prod 𝓘(ℝ, E))) (𝓡 n) ∞
          (fun p : TotalSpace E (fun x : M ↦ TangentSpace (𝓡 n) x) ×
              TotalSpace E (fun x : M ↦ TangentSpace (𝓡 n) x) ↦ p.2.proj) :=
        (contMDiff_proj (IB := 𝓡 n) (E := fun x : M ↦ TangentSpace (𝓡 n) x)).comp
          (contMDiff_snd (I := (𝓡 n).prod 𝓘(ℝ, E)) (J := (𝓡 n).prod 𝓘(ℝ, E)))
      intro p
      rw [contMDiffAt_totalSpace_iff]
      exact ⟨hproj p, heval p⟩
    have hcomp := hcur.comp
      (contMDiff_id.prodMk (contMDiff_proj (IB := 𝓡 n) (E := TangentSpace (𝓡 n))))
    refine hcomp.congr fun p ↦ ?_
    refine congrArg
      (TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ) p.proj) ?_
    ext w
    rfl
  · change inner ℝ v w = -((mvfderiv (𝓡 n) ν x v) (mvfderiv (𝓡 n) f x w))
    rw [hS.dconormal_df, neg_neg]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma mvfderiv_eval_apply {α : M → StrongDual ℝ V} {β : M → V} {p : M}
    (hα : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V) α p)
    (hβ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) β p) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ α q (β q)) p X =
      mvfderiv (𝓡 n) α p X (β p) + α p (mvfderiv (𝓡 n) β p X) := by
  let ev : StrongDual ℝ V →L[ℝ] V →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ (StrongDual ℝ V)
  have hbil : HasFDerivAt (fun z : StrongDual ℝ V × V ↦ z.1 z.2)
      (ev.deriv₂ (α p, β p)) (α p, β p) :=
    ev.isBoundedBilinearMap.hasFDerivAt (α p, β p)
  have hprod : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V × V)
      (fun q ↦ (α q, β q)) p :=
    hα.prodMk_space hβ
  have hprod_apply : mvfderiv (𝓡 n) (fun q ↦ (α q, β q)) p X =
      (mvfderiv (𝓡 n) α p X, mvfderiv (𝓡 n) β p X) := by
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ (StrongDual ℝ V) V).mvfderiv_comp_apply hprod X).symm
    · exact ((ContinuousLinearMap.snd ℝ (StrongDual ℝ V) V).mvfderiv_comp_apply hprod X).symm
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := 𝓡 n)
    (g := fun q ↦ (α q, β q)) (φ := fun z : StrongDual ℝ V × V ↦ z.1 z.2)
    hbil.differentiableAt hprod X
  change mvfderiv (𝓡 n)
    ((fun z : StrongDual ℝ V × V ↦ z.1 z.2) ∘ fun q ↦ (α q, β q)) p X = _
  rw [hcomp, hbil.fderiv, hprod_apply]
  simp [ev, add_comm]
  rfl

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma mvfderiv_smul_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : M → ℝ} {b : M → W} {p : M}
    (ha : MDifferentiableAt (𝓡 n) 𝓘(ℝ) a p) (hb : MDifferentiableAt (𝓡 n) 𝓘(ℝ, W) b p)
    (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ a q • b q) p X =
      mvfderiv (𝓡 n) a p X • b p + a p • mvfderiv (𝓡 n) b p X := by
  let sm : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hbil : HasFDerivAt (fun z : ℝ × W ↦ z.1 • z.2) (sm.deriv₂ (a p, b p)) (a p, b p) :=
    sm.isBoundedBilinearMap.hasFDerivAt (a p, b p)
  have hprod : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ × W) (fun q ↦ (a q, b q)) p :=
    ha.prodMk_space hb
  have hprod_apply : mvfderiv (𝓡 n) (fun q ↦ (a q, b q)) p X =
      (mvfderiv (𝓡 n) a p X, mvfderiv (𝓡 n) b p X) := by
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ ℝ W).mvfderiv_comp_apply hprod X).symm
    · exact ((ContinuousLinearMap.snd ℝ ℝ W).mvfderiv_comp_apply hprod X).symm
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := 𝓡 n)
    (g := fun q ↦ (a q, b q)) (φ := fun z : ℝ × W ↦ z.1 • z.2)
    hbil.differentiableAt hprod X
  change mvfderiv (𝓡 n) ((fun z : ℝ × W ↦ z.1 • z.2) ∘ fun q ↦ (a q, b q)) p X = _
  rw [hcomp, hbil.fderiv, hprod_apply]
  simp [sm, add_comm]
  rfl

/-- The chosen primal Blaschke connection `∇` of a hyperbolic affine sphere. -/
noncomputable def IsHyperbolicAffineSphere.primalConn
    (hS : IsHyperbolicAffineSphere n f ν lam) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) :=
  hS.exists_connections.choose

/-- The chosen dual Blaschke connection `∇̄` of a hyperbolic affine sphere. -/
noncomputable def IsHyperbolicAffineSphere.dualConn
    (hS : IsHyperbolicAffineSphere n f ν lam) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) :=
  hS.exists_connections.choose_spec.choose

lemma IsHyperbolicAffineSphere.primalConn_smooth (hS : IsHyperbolicAffineSphere n f ν lam) :
    CovariantDerivative.ContMDiffCovariantDerivative hS.primalConn ∞ :=
  hS.exists_connections.choose_spec.choose_spec.1

lemma IsHyperbolicAffineSphere.dualConn_smooth (hS : IsHyperbolicAffineSphere n f ν lam) :
    CovariantDerivative.ContMDiffCovariantDerivative hS.dualConn ∞ :=
  hS.exists_connections.choose_spec.choose_spec.2.1

lemma IsHyperbolicAffineSphere.primalConn_isTorsionFree
    (hS : IsHyperbolicAffineSphere n f ν lam) : hS.primalConn.IsTorsionFree :=
  hS.exists_connections.choose_spec.choose_spec.2.2.1

lemma IsHyperbolicAffineSphere.dualConn_isTorsionFree
    (hS : IsHyperbolicAffineSphere n f ν lam) : hS.dualConn.IsTorsionFree :=
  hS.exists_connections.choose_spec.choose_spec.2.2.2.1

lemma IsHyperbolicAffineSphere.primal_gauss (hS : IsHyperbolicAffineSphere n f ν lam)
    {Y : Π x : M, TangentSpace (𝓡 n) x} (hY : CMDiff ∞ (T% Y)) (p : M)
    (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) f q (Y q)) p X =
      mvfderiv (𝓡 n) f p (hS.primalConn Y p X) + inner ℝ X (Y p) • (lam • f p) :=
  hS.exists_connections.choose_spec.choose_spec.2.2.2.2.1 Y hY p X

lemma IsHyperbolicAffineSphere.dual_gauss (hS : IsHyperbolicAffineSphere n f ν lam)
    {Y : Π x : M, TangentSpace (𝓡 n) x} (hY : CMDiff ∞ (T% Y)) (p : M)
    (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) ν q (Y q)) p X =
      mvfderiv (𝓡 n) ν p (hS.dualConn Y p X) + (lam * inner ℝ X (Y p)) • ν p :=
  hS.exists_connections.choose_spec.choose_spec.2.2.2.2.2.1 Y hY p X

lemma IsHyperbolicAffineSphere.apolarity_diff (hS : IsHyperbolicAffineSphere n f ν lam)
    (p : M) (X : TangentSpace (𝓡 n) p) :
    LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
      (((hS.primalConn.difference hS.dualConn p).flip X).toLinearMap) = 0 :=
  hS.exists_connections.choose_spec.choose_spec.2.2.2.2.2.2 p X

/-- The Pick `(1, 2)`-tensor `A_p(X, Y) = ½(∇ - ∇̄)_p(Y, X) = (∇ - ∇^g)_p(Y, X)` of a hyperbolic
affine sphere. -/
noncomputable def IsHyperbolicAffineSphere.pickTensor
    (hS : IsHyperbolicAffineSphere n f ν lam) (p : M) :
    TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p :=
  (1 / 2 : ℝ) • (hS.primalConn.difference hS.dualConn p).flip

lemma IsHyperbolicAffineSphere.pickTensor_apply (hS : IsHyperbolicAffineSphere n f ν lam)
    (p : M) (X Y : TangentSpace (𝓡 n) p) :
    hS.pickTensor p X Y = (1 / 2 : ℝ) • hS.primalConn.difference hS.dualConn p Y X := rfl

/-- Apolarity: `trace (Y ↦ A_p(X, Y)) = 0`. -/
@[simp]
theorem IsHyperbolicAffineSphere.trace_pickTensor (hS : IsHyperbolicAffineSphere n f ν lam)
    (p : M) (X : TangentSpace (𝓡 n) p) :
    LinearMap.trace ℝ (TangentSpace (𝓡 n) p) (hS.pickTensor p X).toLinearMap = 0 := by
  have h : (hS.pickTensor p X).toLinearMap =
      (1 / 2 : ℝ) • (((hS.primalConn.difference hS.dualConn p).flip X).toLinearMap) := by
    ext Y; rfl
  rw [h, map_smul, hS.apolarity_diff, smul_zero]

/-- The primal and dual Blaschke connections are conjugate with respect to the Blaschke metric on
smooth vector fields: `X ⟪Y, Z⟫ = ⟪∇̄_X Y, Z⟫ + ⟪Y, ∇_X Z⟫`. -/
theorem IsHyperbolicAffineSphere.mvfderiv_inner_eq_dual_add_primal
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {Y Z : Π x : M, TangentSpace (𝓡 n) x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (p : M) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ inner ℝ (Y q) (Z q)) p X =
      inner ℝ (hS.dualConn Y p X) (Z p) + inner ℝ (Y p) (hS.primalConn Z p X) := by
  have heq : (fun q ↦ inner ℝ (Y q) (Z q)) =
      -(fun q ↦ (mvfderiv (𝓡 n) ν q (Y q)) (mvfderiv (𝓡 n) f q (Z q))) := by
    funext q; simp only [Pi.neg_apply, hS.dconormal_df, neg_neg]
  have hα : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V)
      (fun q ↦ mvfderiv (𝓡 n) ν q (Y q)) p :=
    (((hS.contMDiff_conormal.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hY)
      p).mdifferentiableAt (by simp)
  have hβ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) (fun q ↦ mvfderiv (𝓡 n) f q (Z q)) p :=
    (((hS.contMDiff_imm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hZ)
      p).mdifferentiableAt (by simp)
  rw [heq, mvfderiv_neg, neg_apply, mvfderiv_eval_apply hα hβ X,
    hS.dual_gauss hY p X, hS.primal_gauss hZ p X]
  simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_smul,
    hS.conormal_mvfderiv, hS.dconormal_affineNormal, hS.dconormal_df]
  ring

section LeviCivitaAndCurvature

variable [T2Space M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

/-- The midpoint `½(∇ + ∇̄)` of the primal and dual Blaschke connections is the Levi-Civita
connection of the Blaschke metric. -/
theorem IsHyperbolicAffineSphere.isLeviCivitaConnection_midpoint
    (hS : IsHyperbolicAffineSphere n f ν lam) :
    (hS.primalConn.affineCombination hS.dualConn (fun _ ↦ 1 / 2)).IsLeviCivitaConnection := by
  let covM := hS.primalConn.affineCombination hS.dualConn (fun _ ↦ 1 / 2)
  let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
  have htf : covM.IsTorsionFree :=
    hS.primalConn_isTorsionFree.affineCombination hS.dualConn_isTorsionFree _
  have hmc_smooth : ∀ (Y Z : Π x : M, TangentSpace (𝓡 n) x),
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ (p : M) (X : TangentSpace (𝓡 n) p),
        mvfderiv (𝓡 n) (fun q ↦ inner ℝ (Y q) (Z q)) p X =
          inner ℝ (covM Y p X) (Z p) + inner ℝ (Y p) (covM Z p X) := by
    intro Y Z hY hZ p X
    have h1 := hS.mvfderiv_inner_eq_dual_add_primal hY hZ p X
    have h2 := hS.mvfderiv_inner_eq_dual_add_primal hZ hY p X
    have hswap : (fun q ↦ inner ℝ (Z q) (Y q)) = fun q ↦ inner ℝ (Y q) (Z q) := by
      funext q; exact real_inner_comm _ _
    rw [hswap] at h2
    simp only [covM, CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
      Pi.sub_apply, Pi.one_apply, add_apply, smul_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (Y p) (hS.dualConn Z p X),
      real_inner_comm (hS.primalConn Y p X) (Z p)] at h2
    linarith
  have hdiff_skew : ∀ (p : M) (X v w : TangentSpace (𝓡 n) p),
      inner ℝ (covM.difference nabla p v X) w +
        inner ℝ v (covM.difference nabla p w X) = 0 := by
    intro p X v w
    obtain ⟨V', _, hV'p⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ X
    obtain ⟨Y, hY, hYp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ v
    obtain ⟨Z, hZ, hZp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ w
    have hY1 : MDiffAt (T% Y) p := (hY p).mdifferentiableAt (by simp)
    have hZ1 : MDiffAt (T% Z) p := (hZ p).mdifferentiableAt (by simp)
    have h1 := hmc_smooth Y Z hY hZ p X
    have h2 :=
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
        V' hY1 hZ1
    dsimp only at h2
    have hdY := congrArg (fun L ↦ L X) (covM.difference_apply nabla hY1)
    have hdZ := congrArg (fun L ↦ L X) (covM.difference_apply nabla hZ1)
    rw [hV'p, hYp, hZp] at h2
    rw [hYp] at hdY h1
    rw [hZp] at hdZ h1
    simp only [sub_apply] at hdY hdZ
    rw [hdY, hdZ, inner_sub_left, inner_sub_right]
    linarith
  refine ⟨?_, (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero covM).mp htf⟩
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro p X Y Z _ hY hZ
  have h2 :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
      X hY hZ
  dsimp only at h2
  have hdY := congrArg (fun L ↦ L (X p)) (covM.difference_apply nabla hY)
  have hdZ := congrArg (fun L ↦ L (X p)) (covM.difference_apply nabla hZ)
  have hsk := hdiff_skew p (X p) (Y p) (Z p)
  simp only [sub_apply] at hdY hdZ
  rw [hdY, hdZ, inner_sub_left, inner_sub_right] at hsk
  linarith

/-- Primal connection equals Levi-Civita plus Pick tensor on differentiable vector fields. -/
theorem IsHyperbolicAffineSphere.primalConn_eq_leviCivita_add_pickTensor
    (hS : IsHyperbolicAffineSphere n f ν lam) {Y : Π x : M, TangentSpace (𝓡 n) x} {p : M}
    (hY : MDiffAt (T% Y) p) (X : TangentSpace (𝓡 n) p) :
    hS.primalConn Y p X =
      CovariantDerivative.leviCivitaConnection (𝓡 n) M Y p X + hS.pickTensor p X (Y p) := by
  have hLC : (hS.primalConn.affineCombination hS.dualConn (fun _ ↦ 1 / 2)) Y p X =
      CovariantDerivative.leviCivitaConnection (𝓡 n) M Y p X :=
    (hS.isLeviCivitaConnection_midpoint.uniqueness
      (hcov' := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n))
      (hY := hY)) X
  have hdiff := congrArg (fun L ↦ L X) (hS.primalConn.difference_apply hS.dualConn hY)
  rw [hS.pickTensor_apply, hdiff, ← hLC]
  simp only [CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, sub_apply, smul_apply, smul_sub]
  module

/-- Dual connection equals Levi-Civita minus Pick tensor on differentiable vector fields. -/
theorem IsHyperbolicAffineSphere.dualConn_eq_leviCivita_sub_pickTensor
    (hS : IsHyperbolicAffineSphere n f ν lam) {Y : Π x : M, TangentSpace (𝓡 n) x} {p : M}
    (hY : MDiffAt (T% Y) p) (X : TangentSpace (𝓡 n) p) :
    hS.dualConn Y p X =
      CovariantDerivative.leviCivitaConnection (𝓡 n) M Y p X - hS.pickTensor p X (Y p) := by
  have hLC : (hS.primalConn.affineCombination hS.dualConn (fun _ ↦ 1 / 2)) Y p X =
      CovariantDerivative.leviCivitaConnection (𝓡 n) M Y p X :=
    (hS.isLeviCivitaConnection_midpoint.uniqueness
      (hcov' := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n))
      (hY := hY)) X
  have hdiff := congrArg (fun L ↦ L X) (hS.primalConn.difference_apply hS.dualConn hY)
  rw [hS.pickTensor_apply, hdiff, ← hLC]
  simp only [CovariantDerivative.affineCombination_toFun, Pi.add_apply, Pi.smul_apply',
    Pi.sub_apply, Pi.one_apply, add_apply, sub_apply, smul_apply, smul_sub]
  module

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M ↦ TangentSpace (𝓡 n) x)] in
/-- Symmetry of the Pick tensor: `A_p(X, Y) = A_p(Y, X)`. -/
theorem IsHyperbolicAffineSphere.pickTensor_comm (hS : IsHyperbolicAffineSphere n f ν lam)
    (p : M) (X Y : TangentSpace (𝓡 n) p) :
    hS.pickTensor p X Y = hS.pickTensor p Y X := by
  obtain ⟨U, hU, hUp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ X
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ Y
  have hU1 : MDiffAt (T% U) p := (hU p).mdifferentiableAt (by simp)
  have hW1 : MDiffAt (T% W) p := (hW p).mdifferentiableAt (by simp)
  have ht1 : hS.primalConn W p (U p) - hS.primalConn U p (W p) = mlieBracket (𝓡 n) U W p :=
    (CovariantDerivative.torsion_eq_zero_iff _).1
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1 hS.primalConn_isTorsionFree)
      hU1 hW1
  have ht2 : hS.dualConn W p (U p) - hS.dualConn U p (W p) = mlieBracket (𝓡 n) U W p :=
    (CovariantDerivative.torsion_eq_zero_iff _).1
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1 hS.dualConn_isTorsionFree)
      hU1 hW1
  have hd1 := congrArg (fun L ↦ L (U p)) (hS.primalConn.difference_apply hS.dualConn hW1)
  have hd2 := congrArg (fun L ↦ L (W p)) (hS.primalConn.difference_apply hS.dualConn hU1)
  rw [hUp, hWp] at ht1 ht2 hd1 hd2
  simp only [sub_apply] at hd1 hd2
  rw [hS.pickTensor_apply, hS.pickTensor_apply, hd1, hd2]
  congr 1
  calc hS.primalConn W p X - hS.dualConn W p X
      = (hS.primalConn W p X - hS.primalConn U p Y) -
          (hS.dualConn W p X - hS.dualConn U p Y) +
          (hS.primalConn U p Y - hS.dualConn U p Y) := by abel
    _ = hS.primalConn U p Y - hS.dualConn U p Y := by rw [ht1, ht2, sub_self, zero_add]

/-- Total symmetry of the cubic form: `⟪A_p(X, Y), Z⟫ = ⟪Y, A_p(X, Z)⟫`. -/
theorem IsHyperbolicAffineSphere.inner_pickTensor_symm (hS : IsHyperbolicAffineSphere n f ν lam)
    (p : M) (X Y Z : TangentSpace (𝓡 n) p) :
    inner ℝ (hS.pickTensor p X Y) Z = inner ℝ Y (hS.pickTensor p X Z) := by
  obtain ⟨V', _, hV'p⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ X
  obtain ⟨U, hU, hUp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ Y
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ Z
  have hU1 : MDiffAt (T% U) p := (hU p).mdifferentiableAt (by simp)
  have hW1 : MDiffAt (T% W) p := (hW p).mdifferentiableAt (by simp)
  have h1 := hS.mvfderiv_inner_eq_dual_add_primal hU hW p X
  have h2 :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
      V' hU1 hW1
  dsimp only at h2
  rw [hS.dualConn_eq_leviCivita_sub_pickTensor hU1 X,
    hS.primalConn_eq_leviCivita_add_pickTensor hW1 X, hUp, hWp] at h1
  rw [hV'p, hUp, hWp] at h2
  rw [inner_sub_left, inner_add_right] at h1
  linarith

/-- In any orthonormal basis `b`, the trace vector `∑ i, A_p(b i, b i)` vanishes. -/
theorem IsHyperbolicAffineSphere.sum_pickTensor_orthonormalBasis
    (hS : IsHyperbolicAffineSphere n f ν lam) {ι : Type*} [Fintype ι] (p : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p)) :
    ∑ i, hS.pickTensor p (b i) (b i) = 0 := by
  refine b.repr.injective (PiLp.ext fun k ↦ ?_)
  rw [map_zero, PiLp.zero_apply, b.repr_apply_apply, inner_sum]
  have htr : ∑ i, inner ℝ (b i) (hS.pickTensor p (b k) (b i)) = 0 := by
    have h1 := LinearMap.trace_eq_sum_inner (hS.pickTensor p (b k)).toLinearMap b
    rw [hS.trace_pickTensor p (b k)] at h1
    simpa only [ContinuousLinearMap.coe_coe] using h1.symm
  calc ∑ i, inner ℝ (b k) (hS.pickTensor p (b i) (b i))
      = ∑ i, inner ℝ (hS.pickTensor p (b i) (b i)) (b k) :=
        Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    _ = ∑ i, inner ℝ (b i) (hS.pickTensor p (b i) (b k)) :=
        Finset.sum_congr rfl fun i _ ↦ hS.inner_pickTensor_symm p (b i) (b i) (b k)
    _ = ∑ i, inner ℝ (b i) (hS.pickTensor p (b k) (b i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hS.pickTensor_comm]
    _ = 0 := htr

omit [T2Space M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
/-- Smoothness of applying the Pick tensor to two smooth vector fields. -/
theorem IsHyperbolicAffineSphere.contMDiff_pickTensor_apply
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {X Y : Π x : M, TangentSpace (𝓡 n) x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun q ↦ hS.pickTensor q (X q) (Y q))) := by
  let _ := hS.primalConn_smooth
  let _ := hS.dualConn_smooth
  have hsm : CMDiff ∞ (T% ((1 / 2 : ℝ) •
      ((fun q ↦ hS.primalConn Y q (X q)) - (fun q ↦ hS.dualConn Y q (X q))))) :=
    contMDiff_const.smul_section
      ((hS.primalConn.contMDiff_apply hX hY).sub_section (hS.dualConn.contMDiff_apply hX hY))
  refine hsm.congr fun q ↦ ?_
  have hY1 : MDiffAt (T% Y) q := (hY q).mdifferentiableAt (by simp)
  have hd := congrArg (fun L ↦ L (X q)) (hS.primalConn.difference_apply hS.dualConn hY1)
  have hval : hS.pickTensor q (X q) (Y q) =
      (1 / 2 : ℝ) • (hS.primalConn Y q (X q) - hS.dualConn Y q (X q)) := by
    simpa [IsHyperbolicAffineSphere.pickTensor_apply, sub_apply] using
      congrArg ((1 / 2 : ℝ) • ·) hd
  exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) q) hval

/-- Hessian of any ambient linear functional `u = φ ∘ f`:
`Hess^g (φ ∘ f)_p(X, Y) = φ (df_p (A_p X Y)) + lam * φ (f p) * ⟪X, Y⟫`. -/
theorem IsHyperbolicAffineSphere.hessian_comp_imm
    (hS : IsHyperbolicAffineSphere n f ν lam) (φ : StrongDual ℝ V) (p : M)
    (X Y : TangentSpace (𝓡 n) p) :
    TauCeti.Manifold.hessian (𝓡 n) (fun q ↦ φ (f q)) p X Y =
      φ (mvfderiv (𝓡 n) f p (hS.pickTensor p X Y)) + lam * φ (f p) * inner ℝ X Y := by
  obtain ⟨V', _, hV'p⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ X
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ Y
  have hW1 : MDiffAt (T% W) p := (hW p).mdifferentiableAt (by simp)
  have hφf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun q ↦ φ (f q)) :=
    φ.contDiff.contMDiff.comp hS.contMDiff_imm
  have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 (fun q ↦ φ (f q)) p := (hφf p).of_le (by simp)
  have hhess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓡 n) p h2 V' W hW1
  have hinner : (fun q ↦ mvfderiv (𝓡 n) (fun r ↦ φ (f r)) q (W q)) =
      fun q ↦ φ (mvfderiv (𝓡 n) f q (W q)) := by
    funext q
    exact φ.mvfderiv_comp_apply ((hS.contMDiff_imm q).mdifferentiableAt (by simp)) (W q)
  have hmdW : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) (fun q ↦ mvfderiv (𝓡 n) f q (W q)) p :=
    (((hS.contMDiff_imm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hW)
      p).mdifferentiableAt (by simp)
  have hcomp1 : mvfderiv (𝓡 n) (fun q ↦ φ (mvfderiv (𝓡 n) f q (W q))) p X =
      φ (mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) f q (W q)) p X) :=
    φ.mvfderiv_comp_apply hmdW X
  have hcomp2 : mvfderiv (𝓡 n) (fun q ↦ φ (f q)) p
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M W p X) =
      φ (mvfderiv (𝓡 n) f p (CovariantDerivative.leviCivitaConnection (𝓡 n) M W p X)) :=
    φ.mvfderiv_comp_apply ((hS.contMDiff_imm p).mdifferentiableAt (by simp)) _
  rw [hV'p, hWp] at hhess
  rw [hhess, hinner, hcomp1, hcomp2, hS.primal_gauss hW p X,
    hS.primalConn_eq_leviCivita_add_pickTensor hW1 X, hWp]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- Laplacian of any ambient linear functional `u = φ ∘ f`:
`Δ_g (φ ∘ f) = n * lam * (φ ∘ f)`. -/
theorem IsHyperbolicAffineSphere.laplaceBeltrami_comp_imm
    (hS : IsHyperbolicAffineSphere n f ν lam) (φ : StrongDual ℝ V) (p : M) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q ↦ φ (f q)) p = n * lam * φ (f p) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) p))) = n := by
    rw [Fintype.card_fin]
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) _ p b]
  simp_rw [hS.hessian_comp_imm φ p, b.inner_eq_one, mul_one, Finset.sum_add_distrib,
    ← map_sum, hS.sum_pickTensor_orthonormalBasis p b, map_zero, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  ring

/-- Hessian of any conormal evaluation `w = fun q ↦ ν q v`:
`Hess^g w_p(X, Y) = -((dν_p (A_p X Y)) v) + lam * w p * ⟪X, Y⟫`. -/
theorem IsHyperbolicAffineSphere.hessian_conormal_eval
    (hS : IsHyperbolicAffineSphere n f ν lam) (v : V) (p : M)
    (X Y : TangentSpace (𝓡 n) p) :
    TauCeti.Manifold.hessian (𝓡 n) (fun q ↦ ν q v) p X Y =
      -((mvfderiv (𝓡 n) ν p (hS.pickTensor p X Y)) v) + lam * ν p v * inner ℝ X Y := by
  let ev : StrongDual ℝ (StrongDual ℝ V) := NormedSpace.inclusionInDoubleDual ℝ V v
  obtain ⟨V', _, hV'p⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ X
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ Y
  have hW1 : MDiffAt (T% W) p := (hW p).mdifferentiableAt (by simp)
  have hνv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun q ↦ ev (ν q)) :=
    ev.contDiff.contMDiff.comp hS.contMDiff_conormal
  have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 (fun q ↦ ν q v) p := (hνv p).of_le (by simp)
  have hhess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓡 n) p h2 V' W hW1
  have hinner : (fun q ↦ mvfderiv (𝓡 n) (fun r ↦ ν r v) q (W q)) =
      fun q ↦ ev (mvfderiv (𝓡 n) ν q (W q)) := by
    funext q
    exact ev.mvfderiv_comp_apply ((hS.contMDiff_conormal q).mdifferentiableAt (by simp)) (W q)
  have hmdW : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V)
      (fun q ↦ mvfderiv (𝓡 n) ν q (W q)) p :=
    (((hS.contMDiff_conormal.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hW)
      p).mdifferentiableAt (by simp)
  have hcomp1 : mvfderiv (𝓡 n) (fun q ↦ ev (mvfderiv (𝓡 n) ν q (W q))) p X =
      ev (mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) ν q (W q)) p X) :=
    ev.mvfderiv_comp_apply hmdW X
  have hcomp2 : mvfderiv (𝓡 n) (fun q ↦ ν q v) p
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M W p X) =
      ev (mvfderiv (𝓡 n) ν p (CovariantDerivative.leviCivitaConnection (𝓡 n) M W p X)) :=
    ev.mvfderiv_comp_apply ((hS.contMDiff_conormal p).mdifferentiableAt (by simp)) _
  have hev : ∀ L : StrongDual ℝ V, ev L = L v := fun _ ↦ rfl
  rw [hV'p, hWp] at hhess
  rw [hhess, hinner, hcomp1, hcomp2, hS.dual_gauss hW p X,
    hS.dualConn_eq_leviCivita_sub_pickTensor hW1 X, hWp]
  simp only [hev, map_sub, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

omit [T2Space M] in
/-- Curvature operator of the primal Blaschke connection:
`R^∇(X, Y) Z = lam • (⟪X, Z⟫ • Y - ⟪Y, Z⟫ • X)`. -/
theorem IsHyperbolicAffineSphere.curvatureOperator_primalConn
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {X Y Z : Π x : M, TangentSpace (𝓡 n) x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : M) :
    hS.primalConn.curvatureOperator X Y Z p =
      lam • (inner ℝ (X p) (Z p) • Y p - inner ℝ (Y p) (Z p) • X p) := by
  let _ := hS.primalConn_smooth
  have : IsManifold (𝓡 n) (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  let dfZ : M → V := fun q ↦ mvfderiv (𝓡 n) f q (Z q)
  have hdfZ : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ dfZ :=
    (hS.contMDiff_imm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hZ
  have hbr := mvfderiv_mlieBracket (I := 𝓡 n) (f := dfZ) (V := X) (W := Y) (x := p)
    (hdfZ p) (by simp) ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))
  have h1 : (fun q ↦ mvfderiv (𝓡 n) dfZ q (Y q)) =
      fun q ↦ mvfderiv (𝓡 n) f q (hS.primalConn Z q (Y q)) +
        inner ℝ (Y q) (Z q) • (lam • f q) :=
    funext fun q ↦ hS.primal_gauss hZ q (Y q)
  have h2 : (fun q ↦ mvfderiv (𝓡 n) dfZ q (X q)) =
      fun q ↦ mvfderiv (𝓡 n) f q (hS.primalConn Z q (X q)) +
        inner ℝ (X q) (Z q) • (lam • f q) :=
    funext fun q ↦ hS.primal_gauss hZ q (X q)
  have hYZ : CMDiff ∞ (T% (fun q ↦ hS.primalConn Z q (Y q))) :=
    hS.primalConn.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun q ↦ hS.primalConn Z q (X q))) :=
    hS.primalConn.contMDiff_apply hX hZ
  have hmd_fYZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V)
      (fun q ↦ mvfderiv (𝓡 n) f q (hS.primalConn Z q (Y q))) p :=
    (((hS.contMDiff_imm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hYZ)
      p).mdifferentiableAt (by simp)
  have hmd_fXZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V)
      (fun q ↦ mvfderiv (𝓡 n) f q (hS.primalConn Z q (X q))) p :=
    (((hS.contMDiff_imm.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hXZ)
      p).mdifferentiableAt (by simp)
  have hmd_inYZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q ↦ inner ℝ (Y q) (Z q)) p :=
    ((hY p).mdifferentiableAt (by simp)).inner_bundle ((hZ p).mdifferentiableAt (by simp))
  have hmd_inXZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q ↦ inner ℝ (X q) (Z q)) p :=
    ((hX p).mdifferentiableAt (by simp)).inner_bundle ((hZ p).mdifferentiableAt (by simp))
  have hmd_lamf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) (fun q ↦ lam • f q) p :=
    (((ContinuousLinearMap.lsmul ℝ ℝ lam).contDiff.contMDiff (n := ∞)).comp
      hS.contMDiff_imm).mdifferentiable (by simp) p
  have hsm_YZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V)
      (fun q ↦ inner ℝ (Y q) (Z q) • (lam • f q)) p :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).isBoundedBilinearMap.differentiableAt
      _).mdifferentiableAt.comp p (hmd_inYZ.prodMk_space hmd_lamf)
  have hsm_XZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V)
      (fun q ↦ inner ℝ (X q) (Z q) • (lam • f q)) p :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).isBoundedBilinearMap.differentiableAt
      _).mdifferentiableAt.comp p (hmd_inXZ.prodMk_space hmd_lamf)
  have hlamf_deriv : ∀ v : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) (fun q ↦ lam • f q) p v = lam • mvfderiv (𝓡 n) f p v := fun v ↦ by
    rw [mvfderiv_const_smul ((hS.contMDiff_imm p).mdifferentiableAt (by simp)) lam,
      smul_apply]
  have hL : mvfderiv (𝓡 n) dfZ p (mlieBracket (𝓡 n) X Y p) =
      mvfderiv (𝓡 n) f p (hS.primalConn Z p (mlieBracket (𝓡 n) X Y p)) +
        inner ℝ (mlieBracket (𝓡 n) X Y p) (Z p) • (lam • f p) :=
    hS.primal_gauss hZ p (mlieBracket (𝓡 n) X Y p)
  have hR1 : mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) dfZ q (Y q)) p (X p) =
      mvfderiv (𝓡 n) f p (hS.primalConn (fun q ↦ hS.primalConn Z q (Y q)) p (X p)) +
        inner ℝ (X p) (hS.primalConn Z p (Y p)) • (lam • f p) +
        (mvfderiv (𝓡 n) (fun q ↦ inner ℝ (Y q) (Z q)) p (X p) • (lam • f p) +
          inner ℝ (Y p) (Z p) • (lam • mvfderiv (𝓡 n) f p (X p))) := by
    rw [h1, mvfderiv_fun_add hmd_fYZ hsm_YZ, add_apply,
      hS.primal_gauss hYZ p (X p), mvfderiv_smul_apply hmd_inYZ hmd_lamf (X p), hlamf_deriv]
  have hR2 : mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) dfZ q (X q)) p (Y p) =
      mvfderiv (𝓡 n) f p (hS.primalConn (fun q ↦ hS.primalConn Z q (X q)) p (Y p)) +
        inner ℝ (Y p) (hS.primalConn Z p (X p)) • (lam • f p) +
        (mvfderiv (𝓡 n) (fun q ↦ inner ℝ (X q) (Z q)) p (Y p) • (lam • f p) +
          inner ℝ (X p) (Z p) • (lam • mvfderiv (𝓡 n) f p (Y p))) := by
    rw [h2, mvfderiv_fun_add hmd_fXZ hsm_XZ, add_apply,
      hS.primal_gauss hXZ p (Y p), mvfderiv_smul_apply hmd_inXZ hmd_lamf (Y p), hlamf_deriv]
  -- Project onto `df_p(T_p M)` using `isCompl_range_span` (modulo `ℝ ∙ (lam • f p)`):
  have heq_vec : mvfderiv (𝓡 n) f p
      (hS.primalConn.curvatureOperator X Y Z p -
        lam • (inner ℝ (X p) (Z p) • Y p - inner ℝ (Y p) (Z p) • X p)) ∈
      (ℝ ∙ (lam • f p)) := by
    have hsub : mvfderiv (𝓡 n) f p
        (hS.primalConn.curvatureOperator X Y Z p -
          lam • (inner ℝ (X p) (Z p) • Y p - inner ℝ (Y p) (Z p) • X p)) =
        (inner ℝ (mlieBracket (𝓡 n) X Y p) (Z p) -
          inner ℝ (X p) (hS.primalConn Z p (Y p)) -
          mvfderiv (𝓡 n) (fun q ↦ inner ℝ (Y q) (Z q)) p (X p) +
          inner ℝ (Y p) (hS.primalConn Z p (X p)) +
          mvfderiv (𝓡 n) (fun q ↦ inner ℝ (X q) (Z q)) p (Y p)) • (lam • f p) := by
      rw [CovariantDerivative.curvatureOperator_apply]
      simp only [map_sub, map_smul, smul_sub]
      rw [hL, hR1, hR2] at hbr
      have hsm1 : inner ℝ (Y p) (Z p) • (lam • mvfderiv (𝓡 n) f p (X p)) =
          lam • (inner ℝ (Y p) (Z p) • mvfderiv (𝓡 n) f p (X p)) := smul_comm _ _ _
      have hsm2 : inner ℝ (X p) (Z p) • (lam • mvfderiv (𝓡 n) f p (Y p)) =
          lam • (inner ℝ (X p) (Z p) • mvfderiv (𝓡 n) f p (Y p)) := smul_comm _ _ _
      rw [hsm1, hsm2] at hbr
      simp only [add_smul, sub_smul]
      apply sub_eq_zero.mp
      have hbr0 : (mvfderiv (𝓡 n) f p (hS.primalConn Z p (mlieBracket (𝓡 n) X Y p)) +
          inner ℝ (mlieBracket (𝓡 n) X Y p) (Z p) • (lam • f p)) -
          (mvfderiv (𝓡 n) f p (hS.primalConn (fun q ↦ hS.primalConn Z q (Y q)) p (X p)) +
            inner ℝ (X p) (hS.primalConn Z p (Y p)) • (lam • f p) +
            (mvfderiv (𝓡 n) (fun q ↦ inner ℝ (Y q) (Z q)) p (X p) • (lam • f p) +
              lam • (inner ℝ (Y p) (Z p) • mvfderiv (𝓡 n) f p (X p))) -
          (mvfderiv (𝓡 n) f p (hS.primalConn (fun q ↦ hS.primalConn Z q (X q)) p (Y p)) +
            inner ℝ (Y p) (hS.primalConn Z p (X p)) • (lam • f p) +
            (mvfderiv (𝓡 n) (fun q ↦ inner ℝ (X q) (Z q)) p (Y p) • (lam • f p) +
              lam • (inner ℝ (X p) (Z p) • mvfderiv (𝓡 n) f p (Y p))))) = 0 :=
        sub_eq_zero.mpr hbr
      rw [← neg_zero, ← hbr0]
      abel
    rw [hsub]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hmem_bot : mvfderiv (𝓡 n) f p
      (hS.primalConn.curvatureOperator X Y Z p -
        lam • (inner ℝ (X p) (Z p) • Y p - inner ℝ (Y p) (Z p) • X p)) = 0 := by
    have hinf := (hS.isCompl_range_span p).disjoint.eq_bot
    have hm : mvfderiv (𝓡 n) f p _ ∈
        LinearMap.range (mvfderiv (𝓡 n) f p).toLinearMap ⊓ (ℝ ∙ (lam • f p)) :=
      ⟨⟨_, rfl⟩, heq_vec⟩
    rw [hinf, Submodule.mem_bot] at hm
    exact hm
  exact sub_eq_zero.mp (hS.injective_mvfderiv p (by rw [hmem_bot, map_zero]))

omit [T2Space M] in
/-- Curvature operator of the dual Blaschke connection:
`R^{∇̄}(X, Y) Z = lam • (⟪X, Z⟫ • Y - ⟪Y, Z⟫ • X)`. -/
theorem IsHyperbolicAffineSphere.curvatureOperator_dualConn
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {X Y Z : Π x : M, TangentSpace (𝓡 n) x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : M) :
    hS.dualConn.curvatureOperator X Y Z p =
      lam • (inner ℝ (X p) (Z p) • Y p - inner ℝ (Y p) (Z p) • X p) := by
  let _ := hS.dualConn_smooth
  have : IsManifold (𝓡 n) (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  let dνZ : M → StrongDual ℝ V := fun q ↦ mvfderiv (𝓡 n) ν q (Z q)
  have hdνZ : ContMDiff (𝓡 n) 𝓘(ℝ, StrongDual ℝ V) ∞ dνZ :=
    (hS.contMDiff_conormal.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hZ
  have hbr := mvfderiv_mlieBracket (I := 𝓡 n) (f := dνZ) (V := X) (W := Y) (x := p)
    (hdνZ p) (by simp) ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))
  have h1 : (fun q ↦ mvfderiv (𝓡 n) dνZ q (Y q)) =
      fun q ↦ mvfderiv (𝓡 n) ν q (hS.dualConn Z q (Y q)) +
        (lam * inner ℝ (Y q) (Z q)) • ν q :=
    funext fun q ↦ hS.dual_gauss hZ q (Y q)
  have h2 : (fun q ↦ mvfderiv (𝓡 n) dνZ q (X q)) =
      fun q ↦ mvfderiv (𝓡 n) ν q (hS.dualConn Z q (X q)) +
        (lam * inner ℝ (X q) (Z q)) • ν q :=
    funext fun q ↦ hS.dual_gauss hZ q (X q)
  have hYZ : CMDiff ∞ (T% (fun q ↦ hS.dualConn Z q (Y q))) :=
    hS.dualConn.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% (fun q ↦ hS.dualConn Z q (X q))) :=
    hS.dualConn.contMDiff_apply hX hZ
  have hmd_νYZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V)
      (fun q ↦ mvfderiv (𝓡 n) ν q (hS.dualConn Z q (Y q))) p :=
    (((hS.contMDiff_conormal.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hYZ)
      p).mdifferentiableAt (by simp)
  have hmd_νXZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V)
      (fun q ↦ mvfderiv (𝓡 n) ν q (hS.dualConn Z q (X q))) p :=
    (((hS.contMDiff_conormal.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hXZ)
      p).mdifferentiableAt (by simp)
  have hmd_aYZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q ↦ lam * inner ℝ (Y q) (Z q)) p :=
    (((ContinuousLinearMap.lsmul ℝ ℝ lam).contDiff.contMDiff (n := ∞)).mdifferentiable
      (by simp) _).comp p
      (((hY p).mdifferentiableAt (by simp)).inner_bundle ((hZ p).mdifferentiableAt (by simp)))
  have hmd_aXZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q ↦ lam * inner ℝ (X q) (Z q)) p :=
    (((ContinuousLinearMap.lsmul ℝ ℝ lam).contDiff.contMDiff (n := ∞)).mdifferentiable
      (by simp) _).comp p
      (((hX p).mdifferentiableAt (by simp)).inner_bundle ((hZ p).mdifferentiableAt (by simp)))
  have hmd_ν : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V) ν p :=
    (hS.contMDiff_conormal p).mdifferentiableAt (by simp)
  have hsm_YZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V)
      (fun q ↦ (lam * inner ℝ (Y q) (Z q)) • ν q) p :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).isBoundedBilinearMap.differentiableAt
      _).mdifferentiableAt.comp p (hmd_aYZ.prodMk_space hmd_ν)
  have hsm_XZ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, StrongDual ℝ V)
      (fun q ↦ (lam * inner ℝ (X q) (Z q)) • ν q) p :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).isBoundedBilinearMap.differentiableAt
      _).mdifferentiableAt.comp p (hmd_aXZ.prodMk_space hmd_ν)
  have hL : mvfderiv (𝓡 n) dνZ p (mlieBracket (𝓡 n) X Y p) =
      mvfderiv (𝓡 n) ν p (hS.dualConn Z p (mlieBracket (𝓡 n) X Y p)) +
        (lam * inner ℝ (mlieBracket (𝓡 n) X Y p) (Z p)) • ν p :=
    hS.dual_gauss hZ p (mlieBracket (𝓡 n) X Y p)
  have hR1 : mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) dνZ q (Y q)) p (X p) =
      mvfderiv (𝓡 n) ν p (hS.dualConn (fun q ↦ hS.dualConn Z q (Y q)) p (X p)) +
        (lam * inner ℝ (X p) (hS.dualConn Z p (Y p))) • ν p +
        (mvfderiv (𝓡 n) (fun q ↦ lam * inner ℝ (Y q) (Z q)) p (X p) • ν p +
          (lam * inner ℝ (Y p) (Z p)) • mvfderiv (𝓡 n) ν p (X p)) := by
    rw [h1, mvfderiv_fun_add hmd_νYZ hsm_YZ, add_apply,
      hS.dual_gauss hYZ p (X p), mvfderiv_smul_apply hmd_aYZ hmd_ν (X p)]
  have hR2 : mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) dνZ q (X q)) p (Y p) =
      mvfderiv (𝓡 n) ν p (hS.dualConn (fun q ↦ hS.dualConn Z q (X q)) p (Y p)) +
        (lam * inner ℝ (Y p) (hS.dualConn Z p (X p))) • ν p +
        (mvfderiv (𝓡 n) (fun q ↦ lam * inner ℝ (X q) (Z q)) p (Y p) • ν p +
          (lam * inner ℝ (X p) (Z p)) • mvfderiv (𝓡 n) ν p (Y p)) := by
    rw [h2, mvfderiv_fun_add hmd_νXZ hsm_XZ, add_apply,
      hS.dual_gauss hXZ p (Y p), mvfderiv_smul_apply hmd_aXZ hmd_ν (Y p)]
  refine ext_inner_right ℝ fun W ↦ ?_
  have htest := congrArg (fun L : StrongDual ℝ V ↦ L (mvfderiv (𝓡 n) f p W)) hbr
  rw [hL, hR1, hR2] at htest
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hS.conormal_mvfderiv, mul_zero,
    add_zero, hS.dconormal_df] at htest
  rw [CovariantDerivative.curvatureOperator_apply, inner_sub_left, inner_sub_left,
    inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
    conj_trivial]
  linarith

/-- Express the curvature of `∇^g ± A` in terms of `R^g`, the covariant derivative of `A`, and
`[A_X, A_Y]`. -/
private lemma curvatureOperator_primal_and_dual_expand
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {X Y Z : Π x : M, TangentSpace (𝓡 n) x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : M) :
    let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
    let covA (U V W : Π x : M, TangentSpace (𝓡 n) x) (q : M) : TangentSpace (𝓡 n) q :=
      nabla (fun r ↦ hS.pickTensor r (V r) (W r)) q (U q) -
        hS.pickTensor q (nabla V q (U q)) (W q) -
        hS.pickTensor q (V q) (nabla W q (U q))
    hS.primalConn.curvatureOperator X Y Z p =
      nabla.curvatureOperator X Y Z p + (covA X Y Z p - covA Y X Z p) +
        (hS.pickTensor p (X p) (hS.pickTensor p (Y p) (Z p)) -
          hS.pickTensor p (Y p) (hS.pickTensor p (X p) (Z p))) ∧
    hS.dualConn.curvatureOperator X Y Z p =
      nabla.curvatureOperator X Y Z p - (covA X Y Z p - covA Y X Z p) +
        (hS.pickTensor p (X p) (hS.pickTensor p (Y p) (Z p)) -
          hS.pickTensor p (Y p) (hS.pickTensor p (X p) (Z p))) := by
  let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
  have hY_lc : CMDiff ∞ (T% (fun q ↦ nabla Z q (Y q))) := nabla.contMDiff_apply hY hZ
  have hX_lc : CMDiff ∞ (T% (fun q ↦ nabla Z q (X q))) := nabla.contMDiff_apply hX hZ
  have hA_YZ : CMDiff ∞ (T% (fun q ↦ hS.pickTensor q (Y q) (Z q))) :=
    hS.contMDiff_pickTensor_apply hY hZ
  have hA_XZ : CMDiff ∞ (T% (fun q ↦ hS.pickTensor q (X q) (Z q))) :=
    hS.contMDiff_pickTensor_apply hX hZ
  have htf_lc : nabla Y p (X p) - nabla X p (Y p) = mlieBracket (𝓡 n) X Y p :=
    (CovariantDerivative.torsion_eq_zero_iff nabla).1
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).2
      ((hX p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))
  have hpr_YZ : (fun q ↦ hS.primalConn Z q (Y q)) =
      (fun q ↦ nabla Z q (Y q)) + (fun q ↦ hS.pickTensor q (Y q) (Z q)) :=
    funext fun q ↦ hS.primalConn_eq_leviCivita_add_pickTensor
      ((hZ q).mdifferentiableAt (by simp)) (Y q)
  have hpr_XZ : (fun q ↦ hS.primalConn Z q (X q)) =
      (fun q ↦ nabla Z q (X q)) + (fun q ↦ hS.pickTensor q (X q) (Z q)) :=
    funext fun q ↦ hS.primalConn_eq_leviCivita_add_pickTensor
      ((hZ q).mdifferentiableAt (by simp)) (X q)
  have hdu_YZ : (fun q ↦ hS.dualConn Z q (Y q)) =
      (fun q ↦ nabla Z q (Y q)) - (fun q ↦ hS.pickTensor q (Y q) (Z q)) :=
    funext fun q ↦ hS.dualConn_eq_leviCivita_sub_pickTensor
      ((hZ q).mdifferentiableAt (by simp)) (Y q)
  have hdu_XZ : (fun q ↦ hS.dualConn Z q (X q)) =
      (fun q ↦ nabla Z q (X q)) - (fun q ↦ hS.pickTensor q (X q) (Z q)) :=
    funext fun q ↦ hS.dualConn_eq_leviCivita_sub_pickTensor
      ((hZ q).mdifferentiableAt (by simp)) (X q)
  have hadd_p : ∀ (σ₁ σ₂ : Π x : M, TangentSpace (𝓡 n) x),
      MDiffAt (T% σ₁) p → MDiffAt (T% σ₂) p → ∀ v : TangentSpace (𝓡 n) p,
      nabla (σ₁ + σ₂) p v = nabla σ₁ p v + nabla σ₂ p v := fun σ₁ σ₂ h1 h2 v ↦ by
    simpa using congrArg (fun L ↦ L v) (nabla.isCovariantDerivativeOnUniv.add h1 h2)
  have hsub_p : ∀ (σ₁ σ₂ : Π x : M, TangentSpace (𝓡 n) x),
      MDiffAt (T% σ₁) p → MDiffAt (T% σ₂) p → ∀ v : TangentSpace (𝓡 n) p,
      nabla (σ₁ - σ₂) p v = nabla σ₁ p v - nabla σ₂ p v := fun σ₁ σ₂ h1 h2 v ↦ by
    simpa using congrArg (fun L ↦ L v) (nabla.isCovariantDerivativeOnUniv.sub h1 h2)
  constructor
  · dsimp only
    rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
      hpr_YZ, hpr_XZ,
      hS.primalConn_eq_leviCivita_add_pickTensor
        (((hY_lc p).add_section (hA_YZ p)).mdifferentiableAt (by simp)) (X p),
      hS.primalConn_eq_leviCivita_add_pickTensor
        (((hX_lc p).add_section (hA_XZ p)).mdifferentiableAt (by simp)) (Y p),
      hS.primalConn_eq_leviCivita_add_pickTensor ((hZ p).mdifferentiableAt (by simp))
        (mlieBracket (𝓡 n) X Y p),
      hadd_p _ _ ((hY_lc p).mdifferentiableAt (by simp))
        ((hA_YZ p).mdifferentiableAt (by simp)),
      hadd_p _ _ ((hX_lc p).mdifferentiableAt (by simp))
        ((hA_XZ p).mdifferentiableAt (by simp))]
    simp only [Pi.add_apply, map_add, ← htf_lc, map_sub, sub_apply]
    dsimp only [nabla]
    abel
  · dsimp only
    rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
      hdu_YZ, hdu_XZ,
      hS.dualConn_eq_leviCivita_sub_pickTensor
        (((hY_lc p).sub_section (hA_YZ p)).mdifferentiableAt (by simp)) (X p),
      hS.dualConn_eq_leviCivita_sub_pickTensor
        (((hX_lc p).sub_section (hA_XZ p)).mdifferentiableAt (by simp)) (Y p),
      hS.dualConn_eq_leviCivita_sub_pickTensor ((hZ p).mdifferentiableAt (by simp))
        (mlieBracket (𝓡 n) X Y p),
      hsub_p _ _ ((hY_lc p).mdifferentiableAt (by simp))
        ((hA_YZ p).mdifferentiableAt (by simp)),
      hsub_p _ _ ((hX_lc p).mdifferentiableAt (by simp))
        ((hA_XZ p).mdifferentiableAt (by simp))]
    simp only [Pi.sub_apply, map_sub, ← htf_lc, sub_apply]
    dsimp only [nabla]
    abel

/-- **Codazzi equation for the Pick tensor**: `(\nabla^g_X A)(Y, Z) = (\nabla^g_Y A)(X, Z)`. -/
theorem IsHyperbolicAffineSphere.codazzi_pickTensor
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {X Y Z : Π x : M, TangentSpace (𝓡 n) x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : M) :
    let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
    nabla (fun r ↦ hS.pickTensor r (Y r) (Z r)) p (X p) -
        hS.pickTensor p (nabla Y p (X p)) (Z p) -
        hS.pickTensor p (Y p) (nabla Z p (X p)) =
      nabla (fun r ↦ hS.pickTensor r (X r) (Z r)) p (Y p) -
        hS.pickTensor p (nabla X p (Y p)) (Z p) -
        hS.pickTensor p (X p) (nabla Z p (Y p)) := by
  obtain ⟨h1, h2⟩ := curvatureOperator_primal_and_dual_expand hS hX hY hZ p
  rw [hS.curvatureOperator_primalConn hX hY hZ p] at h1
  rw [hS.curvatureOperator_dualConn hX hY hZ p] at h2
  dsimp only at h1 h2
  have hdiff : (2 : ℝ) •
      ((CovariantDerivative.leviCivitaConnection (𝓡 n) M
          (fun r ↦ hS.pickTensor r (Y r) (Z r)) p (X p) -
        hS.pickTensor p (CovariantDerivative.leviCivitaConnection (𝓡 n) M Y p (X p)) (Z p) -
        hS.pickTensor p (Y p) (CovariantDerivative.leviCivitaConnection (𝓡 n) M Z p (X p))) -
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M
          (fun r ↦ hS.pickTensor r (X r) (Z r)) p (Y p) -
        hS.pickTensor p (CovariantDerivative.leviCivitaConnection (𝓡 n) M X p (Y p)) (Z p) -
        hS.pickTensor p (X p)
          (CovariantDerivative.leviCivitaConnection (𝓡 n) M Z p (Y p)))) = 0 := by
    have h0 := sub_eq_zero.mpr (h1.symm.trans h2)
    rw [two_smul, ← h0]
    abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left two_ne_zero)

/-- **Gauss curvature equation for the Blaschke Levi-Civita connection**:
`R^g(X, Y) Z = lam • (⟪X, Z⟫ • Y - ⟪Y, Z⟫ • X) - (A(X, A(Y, Z)) - A(Y, A(X, Z)))`. -/
theorem IsHyperbolicAffineSphere.curvatureTensor_leviCivita
    (hS : IsHyperbolicAffineSphere n f ν lam) (p : M) (X Y Z : TangentSpace (𝓡 n) p) :
    (CovariantDerivative.leviCivitaConnection (𝓡 n) M).curvatureTensor p X Y Z =
      lam • (inner ℝ X Z • Y - inner ℝ Y Z • X) -
        (hS.pickTensor p X (hS.pickTensor p Y Z) - hS.pickTensor p Y (hS.pickTensor p X Z)) := by
  obtain ⟨U, hU, hUp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ X
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ Y
  obtain ⟨S, hS', hSp⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
    (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ Z
  obtain ⟨h1, h2⟩ := curvatureOperator_primal_and_dual_expand hS hU hW hS' p
  rw [hS.curvatureOperator_primalConn hU hW hS' p] at h1
  rw [hS.curvatureOperator_dualConn hU hW hS' p] at h2
  dsimp only at h1 h2
  have hcurv :=
    (CovariantDerivative.leviCivitaConnection (𝓡 n) M).curvatureTensor_apply p hU hW hS'
  rw [hUp, hWp, hSp] at h1 h2 hcurv
  rw [hcurv]
  have hsum : (2 : ℝ) •
      ((CovariantDerivative.leviCivitaConnection (𝓡 n) M).curvatureOperator U W S p -
        (lam • (inner ℝ X Z • Y - inner ℝ Y Z • X) -
          (hS.pickTensor p X (hS.pickTensor p Y Z) -
            hS.pickTensor p Y (hS.pickTensor p X Z)))) = 0 := by
    have hadd0 := sub_eq_zero.mpr (congrArg₂ (· + ·) h1 h2)
    rw [two_smul, ← neg_zero, ← hadd0]
    abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left two_ne_zero)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma card_eq_dim_of_orthonormalBasis {ι : Type*} [Fintype ι] (p : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p)) :
    (Fintype.card ι : ℝ) = (n : ℝ) := by
  have h1 : Fintype.card ι = Module.finrank ℝ (TangentSpace (𝓡 n) p) := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  have h2 : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  exact_mod_cast h1.trans h2

/-- **Calabi's Ricci identity**:
`Ric^g(X, X) = -(n - 1) λ ‖X‖² + ∑ i, ‖A(X, b i)‖²`. -/
theorem IsHyperbolicAffineSphere.ricciTensor_eq
    (hS : IsHyperbolicAffineSphere n f ν lam) {ι : Type*} [Fintype ι] (p : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p)) (X : TangentSpace (𝓡 n) p) :
    (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor p X X =
      -(((n : ℝ) - 1) * lam * ‖X‖ ^ 2) + ∑ i, ‖hS.pickTensor p X (b i)‖ ^ 2 := by
  rw [(CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor_eq_sum_inner p b X X]
  have hcard : (Fintype.card ι : ℝ) = (n : ℝ) := card_eq_dim_of_orthonormalBasis p b
  have hterm : ∀ i : ι,
      inner ℝ (b i) ((CovariantDerivative.leviCivitaConnection (𝓡 n) M).curvatureTensor p
          (b i) X X) =
        lam * (inner ℝ (b i) X ^ 2 - ‖X‖ ^ 2) -
          inner ℝ (hS.pickTensor p (b i) (b i)) (hS.pickTensor p X X) +
          ‖hS.pickTensor p X (b i)‖ ^ 2 := fun i ↦ by
    have hA1 : inner ℝ (b i) (hS.pickTensor p (b i) (hS.pickTensor p X X)) =
        inner ℝ (hS.pickTensor p (b i) (b i)) (hS.pickTensor p X X) :=
      (hS.inner_pickTensor_symm p (b i) (b i) (hS.pickTensor p X X)).symm
    have hA2 : inner ℝ (b i) (hS.pickTensor p X (hS.pickTensor p (b i) X)) =
        ‖hS.pickTensor p X (b i)‖ ^ 2 := by
      rw [← hS.inner_pickTensor_symm p X (b i) (hS.pickTensor p (b i) X),
        hS.pickTensor_comm p (b i) X, real_inner_self_eq_norm_sq]
    rw [hS.curvatureTensor_leviCivita p (b i) X X, inner_sub_right, inner_smul_right,
      inner_sub_right, inner_smul_right, inner_smul_right, b.inner_eq_one, mul_one,
      real_inner_self_eq_norm_sq, inner_sub_right, hA1, hA2, sq]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← sum_inner, hS.sum_pickTensor_orthonormalBasis p b,
    inner_zero_left, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hparseval : ∑ i, inner ℝ (b i) X ^ 2 = ‖X‖ ^ 2 := by
    simpa only [sq, real_inner_comm X (b _), real_inner_self_eq_norm_sq] using
      b.sum_inner_mul_inner X X
  rw [hparseval]
  ring

/-- **Calabi's Ricci curvature lower bound**: `Ric^g(X, X) ≥ -(n - 1) λ ‖X‖²`. -/
theorem IsHyperbolicAffineSphere.ricciTensor_ge
    (hS : IsHyperbolicAffineSphere n f ν lam) (p : M) (X : TangentSpace (𝓡 n) p) :
    -(((n : ℝ) - 1) * lam * ‖X‖ ^ 2) ≤
      (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor p X X := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  rw [hS.ricciTensor_eq p b X]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖hS.pickTensor p X (b i)‖]

/-- **Exact Bochner identity for ambient linear functionals `u = φ ∘ f`**:
`Δ_g (‖∇u‖²) = 2 λ ‖∇u‖² + 2 n λ² u² + 4 ∑ i, ‖A(∇u, b i)‖²`. -/
theorem IsHyperbolicAffineSphere.laplaceBeltrami_norm_sq_mgradient_comp_imm
    (hS : IsHyperbolicAffineSphere n f ν lam) (φ : StrongDual ℝ V) {ι : Type*} [Fintype ι]
    (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p)) :
    let u : M → ℝ := fun q ↦ φ (f q)
    TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (fun q ↦ ‖TauCeti.Manifold.mgradient (𝓡 n) u q‖ ^ 2) p =
      2 * lam * ‖TauCeti.Manifold.mgradient (𝓡 n) u p‖ ^ 2 + 2 * (n : ℝ) * lam ^ 2 * (u p) ^ 2 +
        4 * ∑ i, ‖hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)‖ ^ 2 := by
  intro u
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u := φ.contDiff.contMDiff.comp hS.contMDiff_imm
  have hboch := TauCeti.Manifold.laplaceBeltrami_norm_sq_mgradient (I := 𝓡 n) hu p b
  have hcard : (Fintype.card ι : ℝ) = (n : ℝ) := card_eq_dim_of_orthonormalBasis p b
  have hdu : ∀ v : TangentSpace (𝓡 n) p,
      φ (mvfderiv (𝓡 n) f p v) = inner ℝ (TauCeti.Manifold.mgradient (𝓡 n) u p) v := fun v ↦ by
    rw [TauCeti.Manifold.inner_mgradient (I := 𝓡 n) (f := u) v]
    exact (φ.mvfderiv_comp_apply ((hS.contMDiff_imm p).mdifferentiableAt (by simp)) v).symm
  -- Compute `∑ i, ∑ j, Hess u(b i, b j)²`
  have hhess_sq : ∑ i, ∑ j, TauCeti.Manifold.hessian (𝓡 n) u p (b i) (b j) ^ 2 =
      ∑ i, ‖hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)‖ ^ 2 +
        (n : ℝ) * lam ^ 2 * (u p) ^ 2 := by
    have hstep : ∀ i j : ι,
        TauCeti.Manifold.hessian (𝓡 n) u p (b i) (b j) =
          inner ℝ (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)) (b j) +
            lam * u p * inner ℝ (b i) (b j) := fun i j ↦ by
      have hsymm :
          inner ℝ (TauCeti.Manifold.mgradient (𝓡 n) u p) (hS.pickTensor p (b i) (b j)) =
            inner ℝ (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)) (b j) := by
        rw [real_inner_comm, hS.inner_pickTensor_symm p (b i) (b j), hS.pickTensor_comm p (b i),
          real_inner_comm]
      rw [hS.hessian_comp_imm φ p (b i) (b j), hdu, hsymm]
    simp_rw [hstep, add_sq, Finset.sum_add_distrib]
    have hsum1 : ∑ i : ι, ∑ j : ι,
        inner ℝ (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)) (b j) ^ 2 =
        ∑ i : ι, ‖hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa only [sq, real_inner_comm (b _), real_inner_self_eq_norm_sq] using
        b.sum_inner_mul_inner (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i))
          (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i))
    have hsum2 : ∑ i : ι, ∑ j : ι,
        2 * inner ℝ (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)) (b j) *
          (lam * u p * inner ℝ (b i) (b j)) = 0 := by
      have horth : ∀ i : ι, ∑ j : ι,
          2 * inner ℝ (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)) (b j) *
            (lam * u p * inner ℝ (b i) (b j)) =
          2 * lam * u p * inner ℝ (b i)
            (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)) := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · rw [b.inner_eq_one, real_inner_comm (b i)]; ring
        · intro j _ hji
          rw [b.orthonormal.2 (Ne.symm hji)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [horth, ← Finset.mul_sum]
      have htr : ∑ i : ι, inner ℝ (b i)
          (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p) (b i)) = 0 := by
        have h1 := LinearMap.trace_eq_sum_inner
          (hS.pickTensor p (TauCeti.Manifold.mgradient (𝓡 n) u p)).toLinearMap b
        rw [hS.trace_pickTensor p _] at h1
        simpa only [ContinuousLinearMap.coe_coe] using h1.symm
      rw [htr, mul_zero]
    have hsum3 : ∑ i : ι, ∑ j : ι, (lam * u p * inner ℝ (b i) (b j)) ^ 2 =
        (n : ℝ) * lam ^ 2 * (u p) ^ 2 := by
      have horth : ∀ i : ι, ∑ j : ι, (lam * u p * inner ℝ (b i) (b j)) ^ 2 =
          lam ^ 2 * (u p) ^ 2 := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · rw [b.inner_eq_one]; ring
        · intro j _ hji
          rw [b.orthonormal.2 (Ne.symm hji)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [horth, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      ring
    rw [hsum1, hsum2, hsum3, add_zero]
  -- Compute `d(Δ u)(∇ u) = n λ ‖∇ u‖²`
  have hlap_eq : TauCeti.Manifold.laplaceBeltrami (𝓡 n) u =
      fun q ↦ ((n : ℝ) * lam) * u q := by
    funext q; exact hS.laplaceBeltrami_comp_imm φ q
  have hdlap : mvfderiv (𝓡 n) (TauCeti.Manifold.laplaceBeltrami (𝓡 n) u) p
      (TauCeti.Manifold.mgradient (𝓡 n) u p) =
      (n : ℝ) * lam * ‖TauCeti.Manifold.mgradient (𝓡 n) u p‖ ^ 2 := by
    rw [hlap_eq]
    have hsm := (ContinuousLinearMap.lsmul ℝ ℝ ((n : ℝ) * lam)).mvfderiv_comp_apply
      ((hu p).mdifferentiableAt (by simp)) (TauCeti.Manifold.mgradient (𝓡 n) u p)
    change (mvfderiv (𝓡 n) ((ContinuousLinearMap.lsmul ℝ ℝ ((n : ℝ) * lam)) ∘ u) p) _ = _
    rw [hsm, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      ← TauCeti.Manifold.inner_mgradient (I := 𝓡 n) (f := u), real_inner_self_eq_norm_sq]
  rw [hboch, hhess_sq, hdlap, hS.ricciTensor_eq p b]
  ring

omit [T2Space M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
/-- **Traceless symmetric Pick inequality (`n ≥ 2`)**:
For any `X ≠ 0`, `∑ i, ‖A_p(X, b i)‖² ≥ (n / (n - 1)) * ⟪A_p(X, X), X⟫² / ‖X‖⁴`. -/
theorem IsHyperbolicAffineSphere.traceless_pick_sq_ge
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p))
    {X : TangentSpace (𝓡 n) p} (hX : X ≠ 0) :
    ((n : ℝ) / ((n : ℝ) - 1)) * (inner ℝ (hS.pickTensor p X X) X) ^ 2 / ‖X‖ ^ 4 ≤
      ∑ i, ‖hS.pickTensor p X (b i)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard : (Fintype.card ι : ℝ) = (n : ℝ) := card_eq_dim_of_orthonormalBasis p b
  let e : TangentSpace (𝓡 n) p := ‖X‖⁻¹ • X
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX)]
  have he_inner : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hparseval : ∑ i : ι, inner ℝ (b i) e ^ 2 = 1 := by
    have h1 := b.sum_inner_mul_inner e e
    simpa only [sq, real_inner_comm e (b _), real_inner_self_eq_norm_sq, he_norm, one_pow,
      mul_one] using h1
  let P : TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) p :=
    fun v ↦ inner ℝ v e • e - ((n : ℝ)⁻¹) • v
  -- Compute `∑ i, ⟪A_p(X, b i), P (b i)⟫ = ⟪A_p(X, e), e⟫`
  have hcross : ∑ i : ι, inner ℝ (hS.pickTensor p X (b i)) (P (b i)) =
      inner ℝ (hS.pickTensor p X e) e := by
    have htr : ∑ i : ι, inner ℝ (b i) (hS.pickTensor p X (b i)) = 0 := by
      have h1 := LinearMap.trace_eq_sum_inner (hS.pickTensor p X).toLinearMap b
      rw [hS.trace_pickTensor p X] at h1
      simpa only [ContinuousLinearMap.coe_coe] using h1.symm
    have hsum1 : ∑ i : ι, inner ℝ (b i) e * inner ℝ (hS.pickTensor p X (b i)) e =
        inner ℝ (hS.pickTensor p X e) e := by
      have hexp : ∑ i : ι, inner ℝ (b i) e • b i = e := b.sum_repr' e
      calc ∑ i : ι, inner ℝ (b i) e * inner ℝ (hS.pickTensor p X (b i)) e
          = ∑ i : ι, inner ℝ (hS.pickTensor p X (inner ℝ (b i) e • b i)) e :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
        _ = inner ℝ (hS.pickTensor p X (∑ i : ι, inner ℝ (b i) e • b i)) e := by
            rw [map_sum, sum_inner]
        _ = inner ℝ (hS.pickTensor p X e) e := by rw [hexp]
    calc ∑ i : ι, inner ℝ (hS.pickTensor p X (b i)) (P (b i))
        = ∑ i : ι, (inner ℝ (b i) e * inner ℝ (hS.pickTensor p X (b i)) e -
            (n : ℝ)⁻¹ * inner ℝ (b i) (hS.pickTensor p X (b i))) :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [P, inner_sub_right, real_inner_smul_right, real_inner_comm (b i)]
      _ = (∑ i : ι, inner ℝ (b i) e * inner ℝ (hS.pickTensor p X (b i)) e) -
            (n : ℝ)⁻¹ * ∑ i : ι, inner ℝ (b i) (hS.pickTensor p X (b i)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = inner ℝ (hS.pickTensor p X e) e := by rw [hsum1, htr, mul_zero, sub_zero]
  -- Compute `∑ i, ‖P (b i)‖² = (n - 1) / n`
  have hPnorm : ∑ i : ι, ‖P (b i)‖ ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := by
    have hterm : ∀ i : ι, ‖P (b i)‖ ^ 2 =
        (1 - 2 / (n : ℝ)) * inner ℝ (b i) e ^ 2 + ((n : ℝ) ^ 2)⁻¹ := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq]
      simp only [P, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        he_inner, b.inner_eq_one, real_inner_comm e (b i)]
      field_simp [hn_pos.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hparseval,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp [hn_pos.ne']
    ring
  -- Cauchy-Schwarz: `(∑ ⟪T b_i, P b_i⟫)² ≤ (∑ ‖T b_i‖²)(∑ ‖P b_i‖²)`
  have hcs : (∑ i : ι, inner ℝ (hS.pickTensor p X (b i)) (P (b i))) ^ 2 ≤
      (∑ i : ι, ‖hS.pickTensor p X (b i)‖ ^ 2) * (∑ i : ι, ‖P (b i)‖ ^ 2) := by
    have h1 : |∑ i : ι, inner ℝ (hS.pickTensor p X (b i)) (P (b i))| ≤
        ∑ i : ι, ‖hS.pickTensor p X (b i)‖ * ‖P (b i)‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
    have h2 : (∑ i : ι, ‖hS.pickTensor p X (b i)‖ * ‖P (b i)‖) ^ 2 ≤
        (∑ i : ι, ‖hS.pickTensor p X (b i)‖ ^ 2) * (∑ i : ι, ‖P (b i)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖hS.pickTensor p X (b i)‖)
        (fun i ↦ ‖P (b i)‖)
    calc (∑ i : ι, inner ℝ (hS.pickTensor p X (b i)) (P (b i))) ^ 2
        = |∑ i : ι, inner ℝ (hS.pickTensor p X (b i)) (P (b i))| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : ι, ‖hS.pickTensor p X (b i)‖ * ‖P (b i)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ i : ι, ‖hS.pickTensor p X (b i)‖ ^ 2) * (∑ i : ι, ‖P (b i)‖ ^ 2) := h2
  rw [hcross, hPnorm] at hcs
  have he_val : inner ℝ (hS.pickTensor p X e) e =
      inner ℝ (hS.pickTensor p X X) X / ‖X‖ ^ 2 := by
    simp only [e, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [norm_ne_zero_iff.mpr hX]
  rw [he_val, div_pow, ← pow_mul] at hcs
  have hmul :
      ((n : ℝ) / ((n : ℝ) - 1)) * (inner ℝ (hS.pickTensor p X X) X ^ 2 / ‖X‖ ^ (2 * 2)) ≤
      ((n : ℝ) / ((n : ℝ) - 1)) *
        ((∑ i : ι, ‖hS.pickTensor p X (b i)‖ ^ 2) * (((n : ℝ) - 1) / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hcs (div_pos hn_pos hn1_pos).le
  have hsimp : ((n : ℝ) / ((n : ℝ) - 1)) *
      ((∑ i : ι, ‖hS.pickTensor p X (b i)‖ ^ 2) * (((n : ℝ) - 1) / (n : ℝ))) =
      ∑ i : ι, ‖hS.pickTensor p X (b i)‖ ^ 2 := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hsimp] at hmul
  simpa only [show 2 * 2 = 4 from rfl, mul_div_assoc] using hmul

end LeviCivitaAndCurvature

end SmoothnessAndConnections

end TauCeti
