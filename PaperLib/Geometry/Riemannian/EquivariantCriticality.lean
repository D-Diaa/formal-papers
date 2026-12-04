module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Symplectic.AlmostComplex

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.DFinsupp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Symplectic.QuadraticForm

/-!
# Equivariant Criticality, Symmetric Hessians, and Pluriharmonic Positivity

Riemannian, representation-theoretic, and complex linear-algebraic criteria for equivariant
criticality, symmetric Hessian eigenspaces, strict local minima, and pluriharmonic positivity.

## Main declarations

* Part 1 (Spectral/bilinear Schur): `TauCeti.eigenspaceSubrepresentation`,
  `TauCeti.existsUnique_eigenspace_of_isIrreducible_symmetric`,
  `TauCeti.existsUnique_bilin_eq_smul_inner_of_isIrreducible`.
* Part 2 (Isotropy criticality, isometry rigidity & Hessian symmetry):
  `TauCeti.fderiv_comp_const_smul_of_invariant`, `TauCeti.fderiv_eq_zero_of_invariants_eq_bot`,
  `TauCeti.Manifold.isotropyRep`, `TauCeti.Manifold.mvfderiv_isotropyRep`,
  `TauCeti.Manifold.isotropyRep_mgradient`,
  `TauCeti.Manifold.mem_criticalPoints_of_invariants_eq_bot`,
  `TauCeti.Manifold.mem_criticalPoints_of_finite_invariants_eq_bot`,
  `TauCeti.Manifold.invariants_eq_bot_of_isom_locally_rigid`,
  `TauCeti.Manifold.criticalHessianOp`, `TauCeti.Manifold.isSymmetric_criticalHessianOp`,
  `TauCeti.Manifold.criticalHessian_isotropyRep`, `TauCeti.Manifold.hessian_isotropyRep`,
  `TauCeti.Manifold.criticalHessianOp_comm_isotropyRep`,
  `TauCeti.Manifold.criticalHessianOpEigenspaceSubrep`,
  `TauCeti.Manifold.existsUnique_eigenspace_of_isIrreducible`,
  `TauCeti.Manifold.existsUnique_criticalHessian_eq_smul_inner_of_isIrreducible`.
* Part 3 (Strict local minimum): `TauCeti.eventually_lt_of_posDef_fderiv_fderiv`,
  `TauCeti.Manifold.eventually_lt_of_posDef_criticalHessian`,
  `TauCeti.Manifold.eventually_lt_of_posDef_hessian`.
* Part 4 (Anti-involutive / pluriharmonic positivity): `TauCeti.IsAntiInvolutiveForm`,
  `TauCeti.mapsTo_eigenspace_neg_of_anticomm`, `TauCeti.eigenspaceEquivNegOfAnticomm`,
  `TauCeti.disjoint_map_of_isAntiInvolutiveForm_posDef`,
  `TauCeti.two_mul_finrank_le_of_isAntiInvolutiveForm_posDef`,
  `TauCeti.exists_posDef_subspace_two_mul_finrank_ge_of_add_comp_pos`,
  `TauCeti.eq_zero_on_of_isAntiInvolutiveForm_of_isIrreducible`,
  `TauCeti.posDef_on_of_isIrreducible_of_add_comp_pos`,
  `TauCeti.posDef_of_iSup_isIrreducible_of_add_comp_pos`,
  `TauCeti.posDef_add_isAntiInvolutiveForm_of_iSup_isIrreducible`.
* Part 5 (Witnesses): `TauCeti.exists_isAntiInvolutiveForm_witness`,
  `TauCeti.exists_not_isAntiInvolutiveForm_witness`,
  `TauCeti.exists_equivariant_strictLocalMin_witness`,
  `TauCeti.exists_reducible_nonPosDef_counterexample`.
-/

public section

open Bundle Filter Function LinearMap Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti

/-! ### Part 1: Equivariant spectral and bilinear Schur lemmas -/

section EquivariantSpectral
variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]

/-- If `A` commutes with a representation `ρ`, every eigenspace of `A` is a subrepresentation. -/
def eigenspaceSubrepresentation (ρ : Representation ℝ G V) (A : V →ₗ[ℝ] V)
    (hcomm : ∀ g : G, ∀ v : V, A (ρ g v) = ρ g (A v)) (μ : ℝ) : Subrepresentation ρ where
  toSubmodule := Module.End.eigenspace A μ
  apply_mem_toSubmodule g v hv := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢; rw [hcomm g v, hv, map_smul]

/-- Definitional formula for `eigenspaceSubrepresentation`. -/
theorem eigenspaceSubrepresentation_def (ρ : Representation ℝ G V) (A : V →ₗ[ℝ] V)
    (hcomm : ∀ g : G, ∀ v : V, A (ρ g v) = ρ g (A v)) (μ : ℝ) :
    (eigenspaceSubrepresentation ρ A hcomm μ).toSubmodule = Module.End.eigenspace A μ := by
  rw [eigenspaceSubrepresentation]

@[simp]
theorem mem_eigenspaceSubrepresentation (ρ : Representation ℝ G V) (A : V →ₗ[ℝ] V)
    (hcomm : ∀ g : G, ∀ v : V, A (ρ g v) = ρ g (A v)) (μ : ℝ) (v : V) :
    v ∈ eigenspaceSubrepresentation ρ A hcomm μ ↔ A v = μ • v :=
  Module.End.mem_eigenspace_iff

private theorem nontrivial_of_isIrreducible_rep {ρ : Representation ℝ G V} [ρ.IsIrreducible] :
    Nontrivial V := by
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  have : Subsingleton (Subrepresentation ρ) :=
    ⟨fun _ _ ↦ Subrepresentation.ext <| Subsingleton.elim _ _⟩
  exact false_of_nontrivial_of_subsingleton (Subrepresentation ρ)
end EquivariantSpectral

section EquivariantSpectralInner
variable {G V : Type*} [Monoid G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem existsUnique_scalar_of_isIrreducible_symmetric
    (ρ : Representation ℝ G V) [ρ.IsIrreducible] (A : V →ₗ[ℝ] V) (hAsymm : A.IsSymmetric)
    (hcomm : ∀ g : G, ∀ v : V, A (ρ g v) = ρ g (A v)) : ∃! μ : ℝ, ∀ v : V, A v = μ • v := by
  have : Nontrivial V := nontrivial_of_isIrreducible_rep (ρ := ρ)
  obtain ⟨u, huEig, huNe⟩ := hAsymm.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  set μ : ℝ := ⨆ x : {x : V // x ≠ 0}, RCLike.re ⟪A x, x⟫_ℝ / ‖(x : V)‖ ^ 2
  let U := eigenspaceSubrepresentation ρ A hcomm μ
  have hUtop : U = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top U).resolve_left fun hbot ↦
    huNe (by have h : u ∈ U := huEig; rwa [hbot] at h)
  have hall : ∀ v : V, A v = μ • v := fun v ↦
    Module.End.mem_eigenspace_iff.mp (by change v ∈ U; rw [hUtop]; trivial)
  exact ⟨μ, hall, fun ν hν ↦ smul_left_injective ℝ huNe ((hν u).symm.trans (hall u))⟩

/-- **Symmetric Schur lemma on an `A`-invariant real-irreducible subrepresentation.** -/
theorem existsUnique_eigenspace_of_isIrreducible_symmetric
    (ρ : Representation ℝ G V) (A : V →ₗ[ℝ] V) (hAsymm : A.IsSymmetric)
    (hcomm : ∀ g : G, ∀ v : V, A (ρ g v) = ρ g (A v))
    (W : Subrepresentation ρ) [W.toRepresentation.IsIrreducible]
    (hAW : ∀ v ∈ W.toSubmodule, A v ∈ W.toSubmodule) :
    ∃! μ : ℝ, W.toSubmodule ≤ Module.End.eigenspace A μ := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_scalar_of_isIrreducible_symmetric W.toRepresentation
    (A.restrict hAW) (hAsymm.restrict_invariant hAW) (fun g v ↦ Subtype.ext (hcomm g v.1))
  exact ⟨μ, fun v hvW ↦ Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (hμ ⟨v, hvW⟩)),
    fun ν hν ↦ huniq ν fun v ↦ Subtype.ext (Module.End.mem_eigenspace_iff.mp (hν v.2))⟩

private def bilinRieszOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) : E →ₗ[ℝ] E :=
  let φ : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun u ↦ (B u).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
  (InnerProductSpace.toDual ℝ E).symm.toLinearMap.comp φ

private theorem inner_bilinRieszOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (u v : E) :
    ⟪bilinRieszOp B u, v⟫_ℝ = B u v := by
  rw [bilinRieszOp]; exact InnerProductSpace.toDual_symm_apply

/-- **Bilinear-form Schur lemma on real-irreducible subrepresentations.** -/
theorem existsUnique_bilin_eq_smul_inner_of_isIrreducible {H : Type*} [Group H]
    (ρ : Representation ℝ H V) (horth : ∀ g : H, ∀ v w : V, ⟪ρ g v, ρ g w⟫_ℝ = ⟪v, w⟫_ℝ)
    (B : LinearMap.BilinForm ℝ V) (hBsymm : ∀ v w : V, B v w = B w v)
    (hBinv : ∀ g : H, ∀ v w : V, B (ρ g v) (ρ g w) = B v w)
    (W : Subrepresentation ρ) [W.toRepresentation.IsIrreducible] :
    ∃! μ : ℝ, ∀ v ∈ W.toSubmodule, ∀ w ∈ W.toSubmodule, B v w = μ * ⟪v, w⟫_ℝ := by
  let Bw : LinearMap.BilinForm ℝ W.toSubmodule := B.comp W.toSubmodule.subtype W.toSubmodule.subtype
  let T := bilinRieszOp Bw
  have hTinner : ∀ u v : W.toSubmodule, ⟪T u, v⟫_ℝ = B u.1 v.1 := inner_bilinRieszOp Bw
  have hTsymm : T.IsSymmetric := fun u v ↦ by
    rw [hTinner u v, hBsymm u.1 v.1, real_inner_comm, hTinner v u]
  have hTcomm : ∀ g : H, ∀ u : W.toSubmodule,
      T (W.toRepresentation g u) = W.toRepresentation g (T u) := fun g u ↦ by
    apply ext_inner_right ℝ; intro v
    have hginv : ρ g (W.toRepresentation g⁻¹ v).1 = v.1 := by
      change ρ g (ρ g⁻¹ v.1) = v.1
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have h1 := horth g (T u).1 (W.toRepresentation g⁻¹ v).1; rw [hginv] at h1
    have h3 := hBinv g u.1 (W.toRepresentation g⁻¹ v).1; rw [hginv] at h3
    change ⟪T (W.toRepresentation g u), v⟫_ℝ = ⟪ρ g (T u).1, v.1⟫_ℝ
    rw [h1, hTinner]; exact h3.trans (hTinner u (W.toRepresentation g⁻¹ v)).symm
  obtain ⟨μ, hTall, huniq⟩ :=
    existsUnique_scalar_of_isIrreducible_symmetric W.toRepresentation T hTsymm hTcomm
  refine ⟨μ, fun v hv w hw ↦ ?_, fun ν hν ↦ huniq ν fun u ↦ ?_⟩
  · have h := hTinner ⟨v, hv⟩ ⟨w, hw⟩; rw [hTall ⟨v, hv⟩, real_inner_smul_left] at h; exact h.symm
  · apply ext_inner_right ℝ; intro v
    rw [hTinner u v, real_inner_smul_left]; exact hν u.1 u.2 v.1 v.2
end EquivariantSpectralInner

/-! ### Part 2: Isotropy tangent representation, equivariant criticality, and Hessian symmetry -/

section NormedSpaceCriticality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Invariance of the Fréchet derivative under a fixing symmetry.** -/
theorem fderiv_comp_const_smul_of_invariant {G : Type*} [SMul G E]
    {x₀ : E} {f : E → ℝ} (hf : DifferentiableAt ℝ f x₀)
    (hinv : ∀ g : G, ∀ x : E, f (g • x) = f x) (g : G) (hfix : g • x₀ = x₀)
    (hg : DifferentiableAt ℝ (g • · : E → E) x₀) (v : E) :
    fderiv ℝ f x₀ (fderiv ℝ (g • · : E → E) x₀ v) = fderiv ℝ f x₀ v := by
  have h := fderiv_comp x₀ (hfix.symm ▸ hf) hg
  rw [show f ∘ (g • · : E → E) = f from funext (hinv g), hfix] at h
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h).symm

private theorem linear_eq_zero_of_finite_invariants_eq_bot {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V)
    (hinv_bot : Representation.invariants ρ = ⊥)
    (L : V →ₗ[ℝ] ℝ) (hLinv : ∀ g : G, ∀ v : V, L (ρ g v) = L v) : L = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Fintype.card G : ℝ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  ext v
  have havg : ρ.averageMap v = 0 := by
    have hmem := ρ.averageMap_invariant v; rw [hinv_bot] at hmem; exact hmem
  have hsum : L (ρ.averageMap v) = L v := by
    simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
      Representation.asAlgebraHom_of, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
      hLinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, invOf_mul_self, one_mul]
  rw [← hsum, havg, map_zero, LinearMap.zero_apply]

/-- **Finite-group equivariant criticality on a normed space.** -/
theorem fderiv_eq_zero_of_invariants_eq_bot {G : Type*} [Group G] [Finite G] [MulAction G E]
    {x₀ : E} (hfix : ∀ g : G, g • x₀ = x₀) (hg : ∀ g : G, DifferentiableAt ℝ (g • · : E → E) x₀)
    (ρ : Representation ℝ G E) (hρ : ∀ g : G, ∀ v : E, ρ g v = fderiv ℝ (g • · : E → E) x₀ v)
    (hinv_bot : Representation.invariants ρ = ⊥) {f : E → ℝ} (hf : DifferentiableAt ℝ f x₀)
    (hfinv : ∀ g : G, ∀ x : E, f (g • x) = f x) : fderiv ℝ f x₀ = 0 := by
  have h := linear_eq_zero_of_finite_invariants_eq_bot ρ hinv_bot (fderiv ℝ f x₀).toLinearMap
    fun g v ↦ by
      change fderiv ℝ f x₀ (ρ g v) = fderiv ℝ f x₀ v
      rw [hρ g v]; exact fderiv_comp_const_smul_of_invariant hf hfinv g (hfix g) (hg g) v
  ext v; exact congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L v) h
end NormedSpaceCriticality

namespace Manifold

section IsotropyRep
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

private def mfderivEnd (φ : M → M) (x₀ : M) : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ :=
  @id (E →L[ℝ] E) (mfderiv I I φ x₀)

variable (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]

/-- The **isotropy tangent representation** at a `G`-fixed point `x₀ : M`. -/
def isotropyRep (x₀ : M) (hfix : ∀ g : G, g • x₀ = x₀) :
    Representation ℝ G (TangentSpace I x₀) where
  toFun g := (mfderivEnd I (g • · : M → M) x₀).toLinearMap
  map_one' := by
    ext v; have h1 : (fun y : M ↦ (1 : G) • y) = _root_.id := funext (one_smul G)
    change (mfderiv I I ((1 : G) • · : M → M) x₀ v : E) = (v : E)
    rw [congrArg (fun φ : M → M ↦ (mfderiv I I φ x₀ v : E)) h1, mfderiv_id]; rfl
  map_mul' g h := by
    ext v
    have hg :=
      (contMDiff_const_smul g (I := I) (n := 1)).mdifferentiableAt (x := h • x₀) one_ne_zero
    have hh := (contMDiff_const_smul h (I := I) (n := 1)).mdifferentiableAt (x := x₀) one_ne_zero
    have hcomp : ((g • · : M → M) ∘ (h • · : M → M)) = ((g * h) • · : M → M) :=
      funext fun y ↦ (mul_smul g h y).symm
    have h1 := congrArg (fun φ : M → M ↦ (mfderiv I I φ x₀ v : E)) hcomp.symm
    have h2 : (mfderiv I I (g • · : M → M) (h • x₀) (mfderiv I I (h • · : M → M) x₀ v) : E) =
        (mfderiv I I (g • · : M → M) x₀ (mfderivEnd I (h • · : M → M) x₀ v) : E) :=
      congrArg (fun y : M ↦ (mfderiv I I (g • · : M → M) y
        (mfderiv I I (h • · : M → M) x₀ v : E) : E)) (hfix h)
    change (mfderiv I I ((g * h) • · : M → M) x₀ v : E) =
      (mfderiv I I (g • · : M → M) x₀ (mfderivEnd I (h • · : M → M) x₀ v) : E)
    rw [h1, mfderiv_comp x₀ hg hh, ContinuousLinearMap.comp_apply, h2]

/-- Definitional formula for `isotropyRep`. -/
theorem isotropyRep_def (x₀ : M) (hfix : ∀ g : G, g • x₀ = x₀) (g : G) (v : TangentSpace I x₀) :
    (isotropyRep I G x₀ hfix g v : E) = mfderiv I I (g • · : M → M) x₀ v := by
  rw [isotropyRep]; rfl

/-- Applying `isotropyRep` to a tangent vector `v` computes `mfderiv I I (g • ·) x₀ v`. -/
@[simp]
theorem isotropyRep_apply (x₀ : M) (hfix : ∀ g : G, g • x₀ = x₀) (g : G) (v : TangentSpace I x₀) :
    (isotropyRep I G x₀ hfix g v : E) = mfderiv I I (g • · : M → M) x₀ v :=
  isotropyRep_def I G x₀ hfix g v

/-- **Invariance of the manifold differential under `isotropyRep`.** -/
theorem mvfderiv_isotropyRep {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x₀)
    (hfinv : ∀ g : G, ∀ y : M, f (g • y) = f y) (g : G) (v : TangentSpace I x₀) :
    mvfderiv I f x₀ (isotropyRep I G x₀ hfix g v) = mvfderiv I f x₀ v := by
  have hg := (contMDiff_const_smul g (I := I) (n := 1)).mdifferentiableAt (x := x₀) one_ne_zero
  have hval : (mfderiv I 𝓘(ℝ) f x₀ v : ℝ) =
      (mfderiv I 𝓘(ℝ) f (g • x₀) (mfderiv I I (g • · : M → M) x₀ v) : ℝ) := by
    have h := congrArg (fun L : TangentSpace I x₀ →L[ℝ] TangentSpace 𝓘(ℝ) (f (g • x₀)) ↦ (L v : ℝ))
      (mfderiv_comp x₀ (by rwa [hfix g]) hg)
    rwa [show f ∘ (g • · : M → M) = f from funext (hfinv g)] at h
  have htr : (mfderiv I 𝓘(ℝ) f (g • x₀) (mfderiv I I (g • · : M → M) x₀ v) : ℝ) =
      (mfderiv I 𝓘(ℝ) f x₀ (isotropyRep I G x₀ hfix g v) : ℝ) := by
    rw [isotropyRep_apply]
    exact congrArg (fun y : M ↦ (mfderiv I 𝓘(ℝ) f y
      (mfderiv I I (g • · : M → M) x₀ v : E) : ℝ)) (hfix g)
  exact htr.symm.trans hval.symm

/-- **Finite-group equivariant criticality on a manifold (metric-free).** -/
theorem mem_criticalPoints_of_finite_invariants_eq_bot [Finite G]
    {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀)
    (hinv_bot : Representation.invariants (isotropyRep I G x₀ hfix) = ⊥)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x₀)
    (hfinv : ∀ g : G, ∀ y : M, f (g • y) = f y) : x₀ ∈ criticalPoints I f := by
  rw [mem_criticalPoints]
  have h := linear_eq_zero_of_finite_invariants_eq_bot (isotropyRep I G x₀ hfix) hinv_bot
    (mvfderiv I f x₀).toLinearMap (mvfderiv_isotropyRep I G hfix hf hfinv)
  ext v; exact congrArg (fun L : TangentSpace I x₀ →ₗ[ℝ] ℝ ↦ L v) h
end IsotropyRep

section RiemannianEquivariant
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]

/-- **Invariance of the Riemannian gradient at a fixed point.** -/
theorem isotropyRep_mgradient {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀)
    (horth : ∀ g : G, ∀ v w : TangentSpace I x₀,
      ⟪isotropyRep I G x₀ hfix g v, isotropyRep I G x₀ hfix g w⟫_ℝ = ⟪v, w⟫_ℝ)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x₀)
    (hfinv : ∀ g : G, ∀ y : M, f (g • y) = f y) (g : G) :
    isotropyRep I G x₀ hfix g (mgradient I f x₀) = mgradient I f x₀ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x₀) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x₀
  apply ext_inner_right ℝ; intro v
  have hinv : isotropyRep I G x₀ hfix g (isotropyRep I G x₀ hfix g⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h1 := horth g (mgradient I f x₀) (isotropyRep I G x₀ hfix g⁻¹ v); rw [hinv] at h1
  rw [h1, inner_mgradient, inner_mgradient, mvfderiv_isotropyRep I G hfix hf hfinv g⁻¹ v]

/-- **Equivariant criticality via an invariant metric (arbitrary group `G`).** -/
theorem mem_criticalPoints_of_invariants_eq_bot {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀)
    (horth : ∀ g : G, ∀ v w : TangentSpace I x₀,
      ⟪isotropyRep I G x₀ hfix g v, isotropyRep I G x₀ hfix g w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hinv_bot : Representation.invariants (isotropyRep I G x₀ hfix) = ⊥)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x₀)
    (hfinv : ∀ g : G, ∀ y : M, f (g • y) = f y) : x₀ ∈ criticalPoints I f := by
  rw [mem_criticalPoints, ← mgradient_eq_zero_iff]
  have hmem : mgradient I f x₀ ∈ Representation.invariants (isotropyRep I G x₀ hfix) :=
    fun g ↦ isotropyRep_mgradient I G hfix horth hf hfinv g
  rw [hinv_bot] at hmem; exact hmem
end RiemannianEquivariant

section RiemannianIsometryRigidity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Riemannian isometry fixed-point rigidity**: if a group `G` acts on a smooth boundaryless
Hausdorff Riemannian manifold `M` by smooth Riemannian isometries fixing `x₀` and `x₀` is an
isolated `G`-fixed point, then the isotropy tangent representation at `x₀` has no nonzero fixed
vectors. Requires no geodesic completeness. -/
theorem invariants_eq_bot_of_isom_locally_rigid
    (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul I 1 G M]
    (φ : G → Isom I M) (hφ : ∀ g : G, ∀ x : M, g • x = φ g x)
    {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀)
    (hrigid : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, (∀ g : G, g • x = x) → x = x₀) :
    Representation.invariants (isotropyRep I G x₀ hfix) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  obtain ⟨U, hU, hUrigid⟩ := hrigid
  let γ : ℝ → M := fun s ↦ riemannianExp I M x₀ (s • v)
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγcont : ContinuousAt γ 0 := (contMDiffAt_riemannianExp_smul_zero x₀ v).continuousAt
  have hγfix : ∀ (s : ℝ) (g : G), g • γ s = γ s := fun s g ↦ by
    have hφeq : ⇑(φ g) = (g • · : M → M) := funext fun x ↦ (hφ g x).symm
    have hφx : φ g x₀ = x₀ := (hφ g x₀).symm.trans (hfix g)
    have hdv : (mfderiv I I (φ g) x₀ v : E) = (v : E) := by
      have hgv := congrArg (fun u : TangentSpace I x₀ ↦ (u : E)) (hv g)
      rw [isotropyRep_apply] at hgv
      exact (congrArg (fun f : M → M ↦ (mfderiv I I f x₀ v : E)) hφeq).trans hgv
    have hdsv : (mfderiv I I (φ g) x₀ (s • v) : E) = ((s • v : TangentSpace I x₀) : E) := by
      rw [map_smul]; exact congrArg (s • ·) hdv
    have hexp := ((φ g).riemannianExp_mfderiv x₀ (s • v)).symm
    have hrew : ∀ {y : M} (_ : y = x₀) (w : TangentSpace I y),
        (w : E) = ((s • v : TangentSpace I x₀) : E) →
        riemannianExp I M y w = riemannianExp I M x₀ (s • v) := by
      rintro _ rfl w hw; exact congrArg (riemannianExp I M _) hw
    change g • riemannianExp I M x₀ (s • v) = riemannianExp I M x₀ (s • v)
    rw [hφ g, hexp]
    exact hrew hφx _ hdsv
  have hconst : γ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ x₀ := by
    filter_upwards [hγcont.preimage_mem_nhds (hγ0.symm ▸ hU)] with s hs
    exact hUrigid (γ s) hs (hγfix s)
  have hvel : curveVelocity I γ 0 = 0 := by
    rw [curveVelocity_apply, hconst.mfderiv_eq]
    change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ x₀) 0 (1 : ℝ) = 0
    rw [mfderiv_const]; rfl
  exact (curveVelocity_riemannianExp_smul_zero (I := I) x₀ v).symm.trans hvel
end RiemannianIsometryRigidity

section CriticalHessianNaturality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

private theorem criticalHessian_comp_of_apply_eq_self {φ : M → M} {f : M → ℝ} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀) (hcrit : mvfderiv I f x₀ = 0)
    (hφ : ContMDiffAt I I 2 φ x₀) (hφx : φ x₀ = x₀) (v w : TangentSpace I x₀) :
    criticalHessian I (f ∘ φ) x₀ v w =
      criticalHessian I f x₀ (mfderivEnd I φ x₀ v) (mfderivEnd I φ x₀ w) := by
  set ψ := extChartAt I x₀; set g := f ∘ ψ.symm; set Φ := ψ ∘ φ ∘ ψ.symm
  have hψinv : ψ.symm (ψ x₀) = x₀ := ψ.left_inv (mem_extChartAt_source (I := I) x₀)
  have hΦx : Φ (ψ x₀) = ψ x₀ := by simp only [Φ, Function.comp_apply, hψinv, hφx]
  have hΦ : ContDiffAt ℝ 2 Φ (ψ x₀) :=
    ((hφx.symm ▸ contMDiffAt_extChartAt (I := I) (n := 2) :
      ContMDiffAt I 𝓘(ℝ, E) 2 ψ (φ x₀)).comp x₀ hφ).contDiffAt_comp_extChartAt_symm
  have hev : (f ∘ φ) ∘ ψ.symm =ᶠ[𝓝 (ψ x₀)] g ∘ Φ := by
    have hmem : (φ ∘ ψ.symm) ⁻¹' ψ.source ∈ 𝓝 (ψ x₀) :=
      ((hψinv.symm ▸ hφ.continuousAt).comp
        (continuousAt_extChartAt_symm (I := I) x₀)).preimage_mem_nhds
        (by simp only [Function.comp_apply, hψinv, hφx]
            exact extChartAt_source_mem_nhds (I := I) x₀)
    filter_upwards [hmem] with z hz
    have hz' : φ (ψ.symm z) ∈ ψ.source := hz
    change f (φ (ψ.symm z)) = f (ψ.symm (ψ (φ (ψ.symm z)))); rw [ψ.left_inv hz']
  have hDΦ : ∀ u : TangentSpace I x₀, (fderiv ℝ Φ (ψ x₀) u : E) = (mfderivEnd I φ x₀ u : E) := by
    intro u; let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
    have hchart : MDifferentiableAt I 𝓘(ℝ, E) ψ (φ x₀) :=
      hφx.symm ▸ mdifferentiableAt_extChartAt (mem_chart_source H x₀)
    have h3 : (fderiv ℝ Φ (ψ x₀) u : E) = (mfderiv I 𝓘(ℝ, E) (ψ ∘ φ) x₀ u : E) :=
      congrArg (fun L : TangentSpace I x₀ →L[ℝ] E ↦ L u)
        (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I) (f := ψ ∘ φ) (x := x₀)).symm
    rw [h3, mfderiv_comp x₀ hchart (hφ.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      congrArg (fun y : M ↦ (mfderiv I 𝓘(ℝ, E) ψ y (mfderiv I I φ x₀ u : E) : E)) hφx,
      mfderiv_extChartAt_self (I := I)]; rfl
  have hcritg : fderiv ℝ g (ψ x₀) = 0 := by rwa [← mvfderiv_eq_fderiv_comp_extChartAt_symm]
  have key := fderiv_fderiv_comp_apply_of_fderiv_eq_zero
    (hΦx.symm ▸ hf.contDiffAt_comp_extChartAt_symm) hΦ (hΦx.symm ▸ hcritg) v w
  rw [← hev.fderiv.fderiv_eq, hΦx] at key; rw [criticalHessian_def, criticalHessian_def]
  change fderiv ℝ (fderiv ℝ ((f ∘ φ) ∘ ψ.symm)) (ψ x₀) v w =
    fderiv ℝ (fderiv ℝ g) (ψ x₀) (mfderivEnd I φ x₀ v : E) (mfderivEnd I φ x₀ w : E)
  rw [key, hDΦ v, hDΦ w]

/-- **Invariance of the critical Hessian under the isotropy representation.** -/
theorem criticalHessian_isotropyRep {G : Type*} [Group G] [MulAction G M]
    [ContMDiffConstSMul I 2 G M] {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀) (hcrit : mvfderiv I f x₀ = 0)
    (hfinv : ∀ g : G, ∀ y : M, f (g • y) = f y) (g : G) (v w : TangentSpace I x₀) :
    criticalHessian I f x₀ (isotropyRep I G x₀ hfix g v) (isotropyRep I G x₀ hfix g w) =
      criticalHessian I f x₀ v w := by
  have h := criticalHessian_comp_of_apply_eq_self I hf hcrit
    (contMDiff_const_smul g (I := I) (n := 2)).contMDiffAt (hfix g) v w
  rw [show f ∘ (g • · : M → M) = f from funext (hfinv g)] at h; exact h.symm
end CriticalHessianNaturality

section CriticalHessianOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **critical Hessian operator** at `x₀ : M`. -/
def criticalHessianOp (f : M → ℝ) (x₀ : M) : TangentSpace I x₀ →ₗ[ℝ] TangentSpace I x₀ :=
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  (Riemannian.Tensor.rieszDual (I := I) x₀).toLinearMap.comp (criticalHessian I f x₀).toLinearMap

/-- Definitional formula for `criticalHessianOp`. -/
theorem criticalHessianOp_def (f : M → ℝ) (x₀ : M) :
    criticalHessianOp I f x₀ =
      (let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
      (Riemannian.Tensor.rieszDual (I := I) x₀).toLinearMap.comp
        (criticalHessian I f x₀).toLinearMap) := by
  rw [criticalHessianOp]

@[simp]
theorem inner_criticalHessianOp (f : M → ℝ) (x₀ : M) (v w : TangentSpace I x₀) :
    ⟪criticalHessianOp I f x₀ v, w⟫_ℝ = criticalHessian I f x₀ v w := by
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  exact Riemannian.Tensor.inner_rieszDual (I := I) (criticalHessian I f x₀ v) w

/-- At a critical point of a `C²` function with a `C¹` metric, `criticalHessianOp` represents
`hessian I f x₀`. -/
theorem inner_criticalHessianOp_eq_hessian [I.Boundaryless]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀) (hcrit : mvfderiv I f x₀ = 0)
    (v w : TangentSpace I x₀) : ⟪criticalHessianOp I f x₀ v, w⟫_ℝ = hessian I f x₀ v w := by
  rw [inner_criticalHessianOp, hessian_eq_criticalHessian hf hcrit]

/-- On a boundaryless manifold, the critical Hessian operator of a `C²` function is symmetric. -/
theorem isSymmetric_criticalHessianOp [I.Boundaryless]
    {f : M → ℝ} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀) :
    (criticalHessianOp I f x₀).IsSymmetric := fun v w ↦ by
  rw [inner_criticalHessianOp, real_inner_comm, inner_criticalHessianOp,
    criticalHessian_apply_swap hf]

variable [I.Boundaryless] {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I 2 G M]

/-- **Invariance of the Riemannian Hessian at a critical point.** -/
theorem hessian_isotropyRep [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀) {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀)
    (hcrit : mvfderiv I f x₀ = 0) (hfinv : ∀ g : G, ∀ y : M, f (g • y) = f y)
    (g : G) (v w : TangentSpace I x₀) :
    hessian I f x₀ (isotropyRep I G x₀ hfix g v) (isotropyRep I G x₀ hfix g w) =
      hessian I f x₀ v w := by
  rw [hessian_eq_criticalHessian hf hcrit, hessian_eq_criticalHessian hf hcrit]
  exact criticalHessian_isotropyRep I hfix hf hcrit hfinv g v w

section EquivariantHessian
variable {x₀ : M} (hfix : ∀ g : G, g • x₀ = x₀)
  (horth : ∀ g : G, ∀ v w : TangentSpace I x₀,
    ⟪isotropyRep I G x₀ hfix g v, isotropyRep I G x₀ hfix g w⟫_ℝ = ⟪v, w⟫_ℝ)
  {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀) (hcrit : mvfderiv I f x₀ = 0)
  (hfinv : ∀ g : G, ∀ y : M, f (g • y) = f y)
include horth hf hcrit hfinv

/-- **Equivariance of the critical Hessian operator.** -/
theorem criticalHessianOp_comm_isotropyRep (g : G) (v : TangentSpace I x₀) :
    criticalHessianOp I f x₀ (isotropyRep I G x₀ hfix g v) =
      isotropyRep I G x₀ hfix g (criticalHessianOp I f x₀ v) := by
  apply ext_inner_right ℝ; intro w; set ρ := isotropyRep I G x₀ hfix
  have hinv : ρ g (ρ g⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h1 := horth g (criticalHessianOp I f x₀ v) (ρ g⁻¹ w); rw [hinv] at h1
  rw [h1, inner_criticalHessianOp, inner_criticalHessianOp]
  have h2 := criticalHessian_isotropyRep I hfix hf hcrit hfinv g v (ρ g⁻¹ w); rwa [hinv] at h2

/-- Every eigenspace of `criticalHessianOp I f x₀` is a subrepresentation of `isotropyRep`. -/
def criticalHessianOpEigenspaceSubrep (μ : ℝ) : Subrepresentation (isotropyRep I G x₀ hfix) :=
  eigenspaceSubrepresentation (isotropyRep I G x₀ hfix) (criticalHessianOp I f x₀)
    (criticalHessianOp_comm_isotropyRep I hfix horth hf hcrit hfinv) μ

/-- Definitional formula for `criticalHessianOpEigenspaceSubrep`. -/
theorem criticalHessianOpEigenspaceSubrep_def (μ : ℝ) :
    (criticalHessianOpEigenspaceSubrep I hfix horth hf hcrit hfinv μ).toSubmodule =
      Module.End.eigenspace (criticalHessianOp I f x₀) μ := by
  rw [criticalHessianOpEigenspaceSubrep, eigenspaceSubrepresentation_def]

/-- **Eigenspace containment for `criticalHessianOp`-invariant irreducible subrepresentations.** -/
theorem existsUnique_eigenspace_of_isIrreducible
    (W : Subrepresentation (isotropyRep I G x₀ hfix)) [W.toRepresentation.IsIrreducible]
    (hHW : ∀ v ∈ W.toSubmodule, criticalHessianOp I f x₀ v ∈ W.toSubmodule) :
    ∃! μ : ℝ, W.toSubmodule ≤ Module.End.eigenspace (criticalHessianOp I f x₀) μ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x₀) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x₀
  exact existsUnique_eigenspace_of_isIrreducible_symmetric (isotropyRep I G x₀ hfix)
    (criticalHessianOp I f x₀) (isSymmetric_criticalHessianOp I hf)
    (criticalHessianOp_comm_isotropyRep I hfix horth hf hcrit hfinv) W hHW

/-- **Restricted Hessian proportionality on any real-irreducible subrepresentation.** -/
theorem existsUnique_criticalHessian_eq_smul_inner_of_isIrreducible
    (W : Subrepresentation (isotropyRep I G x₀ hfix)) [W.toRepresentation.IsIrreducible] :
    ∃! μ : ℝ, ∀ v ∈ W.toSubmodule, ∀ w ∈ W.toSubmodule,
      criticalHessian I f x₀ v w = μ * ⟪v, w⟫_ℝ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x₀) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x₀
  exact existsUnique_bilin_eq_smul_inner_of_isIrreducible (isotropyRep I G x₀ hfix) horth
    (criticalHessian I f x₀).toBilinForm (criticalHessian_apply_swap hf)
    (criticalHessian_isotropyRep I hfix hf hcrit hfinv) W
end EquivariantHessian
end CriticalHessianOperator
end Manifold

/-! ### Part 3: Strict local minimum from positive-definite `C²` Hessian -/

section StrictLocalMin
/-- **Second-derivative test on a finite-dimensional normed space.** -/
theorem eventually_lt_of_posDef_fderiv_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) (hcrit : fderiv ℝ f x₀ = 0)
    (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x₀ v v) :
    ∀ᶠ y in 𝓝 x₀, y ≠ x₀ → f x₀ < f y := by
  by_cases hsub : Subsingleton E
  · exact Eventually.of_forall fun y hy ↦ (hy (Subsingleton.elim y x₀)).elim
  rw [not_subsingleton_iff_nontrivial] at hsub
  have hS_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  let Q : E → ℝ := fun v ↦ fderiv ℝ (fderiv ℝ f) x₀ v v
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS_ne
    ((fderiv ℝ (fderiv ℝ f) x₀).continuous.clm_apply continuous_id).continuousOn
  set c : ℝ := Q u₀
  have hc : 0 < c := hpos u₀ fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu₀; exact zero_ne_one hu₀
  have hQbound : ∀ v : E, c * ‖v‖ ^ 2 ≤ Q v := fun v ↦ by
    by_cases hv : v = 0
    · simp [Q, hv]
    · set u := ‖v‖⁻¹ • v
      have hu : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hQv : Q v = ‖v‖ ^ 2 * Q u := by
        conv_lhs =>
          rw [show v = ‖v‖ • u by simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]]
        simp only [Q, map_smul, smul_apply, smul_eq_mul]; ring
      have hcu : c ≤ Q u := hmin hu; rw [hQv]; nlinarith [sq_nonneg ‖v‖]
  have hD2_ev : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x₀‖ < c / 2 := by
    have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x₀ :=
      ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    filter_upwards [(Metric.tendsto_nhds.mp hD2_cont.tendsto) (c / 2) (half_pos hc)] with z hz
    rwa [dist_eq_norm] at hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hf.eventually (by simp)).and hD2_ev)
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun y hy hne ↦ ?_⟩
  set v : E := y - x₀; have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  let γ : ℝ → E := fun t ↦ x₀ + t • v; let g : ℝ → ℝ := f ∘ γ
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) x₀ < r := fun t ht ↦ by
    rw [show dist (γ t) x₀ = |t| * ‖v‖ by simp [γ, dist_eq_norm, norm_smul], abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2)
      (by simpa [v, dist_eq_norm] using hy)
  have hgC2 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g t := fun t ht ↦
    (hball (hγ_mem t ht)).1.comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hhasDeriv_γ : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h := (hasDerivAt_id' t).smul_const v; rw [one_smul] at h; exact h.const_add x₀
  have hderiv_γ : ∀ t : ℝ, deriv γ t = v := fun t ↦ (hhasDeriv_γ t).deriv
  have hg_d1 : deriv g 0 = 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f x₀) (γ 0) := by
      simpa [γ] using (hf.differentiableAt (by norm_num)).hasFDerivAt
    rw [(hf0.comp_hasDerivAt 0 (hhasDeriv_γ 0)).deriv, hcrit, zero_apply]
  obtain ⟨θ, hθ, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (n := 1)
    zero_ne_one fun t ht ↦
      (hgC2 t (by simpa [uIcc_of_le zero_le_one] using ht)).contDiffWithinAt
  have hθIcc : θ ∈ Icc (0 : ℝ) 1 := by simpa [uIoo_of_le zero_le_one] using Ioo_subset_Icc_self hθ
  have hpoly : taylorWithinEval g 1 (uIcc 0 1) 0 1 = f x₀ := by
    have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact uniqueDiffOn_Icc zero_lt_one
    have hd0 : derivWithin g (uIcc 0 1) 0 = 0 := by
      rw [((hgC2 0 ⟨le_rfl, zero_le_one⟩).differentiableAt
        (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin (huniq 0 left_mem_uIcc), hg_d1]
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd0]; simp [g, γ]
  rw [hpoly] at hTaylor
  have hg_d2 : iteratedDeriv 2 g θ = fderiv ℝ (fderiv ℝ f) (γ θ) v v := by
    rw [iteratedDeriv_two_comp (hball (hγ_mem θ hθIcc)).1
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)), hderiv_γ θ,
      iteratedDeriv_succ, iteratedDeriv_one, funext hderiv_γ, deriv_const, map_zero, add_zero]
  have hdiff_bound :
      |fderiv ℝ (fderiv ℝ f) (γ θ) v v - fderiv ℝ (fderiv ℝ f) x₀ v v| ≤ (c / 2) * ‖v‖ ^ 2 := by
    set D := fderiv ℝ (fderiv ℝ f) (γ θ) - fderiv ℝ (fderiv ℝ f) x₀
    have h1 := ContinuousLinearMap.le_opNorm D v
    have h2 := ContinuousLinearMap.le_opNorm (D v) v
    have h3 : ‖D‖ ≤ c / 2 := (hball (hγ_mem θ hθIcc)).2.le
    change |D v v| ≤ (c / 2) * ‖v‖ ^ 2; rw [← Real.norm_eq_abs]
    nlinarith [norm_nonneg v, sq_nonneg ‖v‖, mul_le_mul_of_nonneg_right h1 (norm_nonneg v),
      mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v‖)]
  have hpos_d2 : 0 < iteratedDeriv 2 g θ := by
    rw [hg_d2]
    nlinarith [hQbound v, (abs_le.mp hdiff_bound).1, pow_pos (norm_pos_iff.mpr hv_ne) 2]
  have hfy : f y - f x₀ = iteratedDeriv 2 g θ / 2 := by
    rw [← show g 1 = f y by simp [g, γ, v]]; simpa [Nat.factorial_two] using hTaylor
  linarith

namespace Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- **Second-derivative test on a manifold (critical Hessian).** -/
theorem eventually_lt_of_posDef_criticalHessian {f : M → ℝ} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀) (hcrit : mvfderiv I f x₀ = 0)
    (hpos : ∀ v : TangentSpace I x₀, v ≠ 0 → 0 < criticalHessian I f x₀ v v) :
    ∀ᶠ y in 𝓝 x₀, y ≠ x₀ → f x₀ < f y := by
  set ψ := extChartAt I x₀
  have hloc := eventually_lt_of_posDef_fderiv_fderiv hf.contDiffAt_comp_extChartAt_symm
    (by rwa [← mvfderiv_eq_fderiv_comp_extChartAt_symm])
    fun v hv ↦ by have h := hpos v hv; rwa [criticalHessian_def] at h
  filter_upwards [(continuousAt_extChartAt (I := I) x₀).eventually hloc,
    extChartAt_source_mem_nhds (I := I) x₀] with y hy hysrc hne
  have hψne : ψ y ≠ ψ x₀ := fun h ↦ hne <| by
    have h1 := congrArg ψ.symm h
    rwa [ψ.left_inv hysrc, ψ.left_inv (mem_extChartAt_source (I := I) x₀)] at h1
  have hlt : f (ψ.symm (ψ x₀)) < f (ψ.symm (ψ y)) := hy hψne
  rwa [ψ.left_inv hysrc, ψ.left_inv (mem_extChartAt_source (I := I) x₀)] at hlt

/-- **Second-derivative test on a Riemannian manifold.** -/
theorem eventually_lt_of_posDef_hessian [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x₀) (hcrit : mvfderiv I f x₀ = 0)
    (hpos : ∀ v : TangentSpace I x₀, v ≠ 0 → 0 < hessian I f x₀ v v) :
    ∀ᶠ y in 𝓝 x₀, y ≠ x₀ → f x₀ < f y :=
  eventually_lt_of_posDef_criticalHessian hf hcrit fun v hv ↦ by
    rw [← hessian_eq_criticalHessian hf hcrit]; exact hpos v hv
end Manifold
end StrictLocalMin

/-! ### Part 4: Anti-involutive (pluriharmonic) forms and real-irreducible positivity -/

section AntiInvolutive
section BasicAntiInvolutive
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A bilinear form `B` on `(E, J)` is **anti-involutive** (`B (J v) (J w) = -B v w`). -/
def IsAntiInvolutiveForm (J : AlmostComplexStructure E) (B : LinearMap.BilinForm ℝ E) : Prop :=
  ∀ v w : E, B (J v) (J w) = -B v w

theorem isAntiInvolutiveForm_iff (J : AlmostComplexStructure E) (B : LinearMap.BilinForm ℝ E) :
    IsAntiInvolutiveForm J B ↔ ∀ v w : E, B (J v) (J w) = -B v w :=
  Iff.rfl

/-- An anti-involutive form satisfies `B v v + B (J v) (J v) = 0`. -/
theorem IsAntiInvolutiveForm.add_apply_self {J : AlmostComplexStructure E}
    {B : LinearMap.BilinForm ℝ E} (hB : IsAntiInvolutiveForm J B) (v : E) :
    B v v + B (J v) (J v) = 0 := by
  rw [hB v v, add_neg_cancel]

/-- Any subspace on which an anti-involutive form is positive definite is totally real. -/
theorem disjoint_map_of_isAntiInvolutiveForm_posDef {J : AlmostComplexStructure E}
    {B : LinearMap.BilinForm ℝ E} (hB : IsAntiInvolutiveForm J B) {V : Submodule ℝ E}
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < B v v) : V ⊓ V.map J.toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro _ ⟨hxV, v, hvV, rfl⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hJv_ne : J v ≠ 0 := fun h0 ↦ hv <| by simpa using congrArg J h0
    linarith [hpos v hvV hv, hpos (J v) hxV hJv_ne, hB v v]

/-- Half-dimension bound for subspaces on which an anti-involutive form is positive definite. -/
theorem two_mul_finrank_le_of_isAntiInvolutiveForm_posDef [FiniteDimensional ℝ E]
    {J : AlmostComplexStructure E} {B : LinearMap.BilinForm ℝ E}
    (hB : IsAntiInvolutiveForm J B) {V : Submodule ℝ E}
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < B v v) : 2 * Module.finrank ℝ V ≤ Module.finrank ℝ E := by
  have hfin : Module.finrank ℝ (V.map J.toLinearMap) = Module.finrank ℝ V := by
    rw [show V.map J.toLinearMap = LinearMap.range (J.toLinearMap.comp V.subtype) by
      rw [LinearMap.range_comp, Submodule.range_subtype]]
    exact LinearMap.finrank_range_of_inj (J.injective.comp Subtype.val_injective)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (V.map J.toLinearMap)
  rw [disjoint_map_of_isAntiInvolutiveForm_posDef hB hpos, finrank_bot, add_zero] at hsum
  have hle := Submodule.finrank_le (V ⊔ V.map J.toLinearMap); omega

/-- If `A` anticommutes with `J`, then `J` maps `eigenspace A μ` into `eigenspace A (-μ)`. -/
theorem mapsTo_eigenspace_neg_of_anticomm {J : AlmostComplexStructure E} {A : E →ₗ[ℝ] E}
    (hanti : ∀ v : E, A (J v) = -J (A v)) (μ : ℝ) :
    Set.MapsTo J (Module.End.eigenspace A μ) (Module.End.eigenspace A (-μ)) := fun v hv ↦ by
  change v ∈ Module.End.eigenspace A μ at hv; change J v ∈ Module.End.eigenspace A (-μ)
  rw [Module.End.mem_eigenspace_iff] at hv ⊢; rw [hanti v, hv, map_smul, neg_smul]
end BasicAntiInvolutive

section InnerAntiInvolutive
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear isometric equivalence between `eigenspace A μ` and `eigenspace A (-μ)` via `J`. -/
def eigenspaceEquivNegOfAnticomm (J : AlmostComplexStructure E)
    (hJiso : ∀ v w : E, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) (A : E →ₗ[ℝ] E)
    (hanti : ∀ v : E, A (J v) = -J (A v)) (μ : ℝ) :
    Module.End.eigenspace A μ ≃ₗᵢ[ℝ] Module.End.eigenspace A (-μ) :=
  LinearEquiv.isometryOfInner
    { toFun := fun v ↦ ⟨J v.1, mapsTo_eigenspace_neg_of_anticomm hanti μ v.2⟩
      map_add' := fun u v ↦ Subtype.ext (J.apply_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (J.apply_smul c u.1)
      invFun := fun w ↦ ⟨-J w.1, by
        have h := mapsTo_eigenspace_neg_of_anticomm hanti (-μ) w.2
        rw [neg_neg] at h; exact (Module.End.eigenspace A μ).neg_mem h⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp) }
    (fun u v ↦ hJiso u.1 v.1)

/-- Definitional evaluation of `eigenspaceEquivNegOfAnticomm`. -/
theorem eigenspaceEquivNegOfAnticomm_def (J : AlmostComplexStructure E)
    (hJiso : ∀ v w : E, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) (A : E →ₗ[ℝ] E)
    (hanti : ∀ v : E, A (J v) = -J (A v)) (μ : ℝ) (v : Module.End.eigenspace A μ) :
    (eigenspaceEquivNegOfAnticomm J hJiso A hanti μ v : E) = J v.1 := by
  rw [eigenspaceEquivNegOfAnticomm]; rfl

@[simp]
theorem eigenspaceEquivNegOfAnticomm_apply (J : AlmostComplexStructure E)
    (hJiso : ∀ v w : E, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) (A : E →ₗ[ℝ] E)
    (hanti : ∀ v : E, A (J v) = -J (A v)) (μ : ℝ) (v : Module.End.eigenspace A μ) :
    (eigenspaceEquivNegOfAnticomm J hJiso A hanti μ v : E) = J v.1 :=
  eigenspaceEquivNegOfAnticomm_def J hJiso A hanti μ v

@[simp]
theorem eigenspaceEquivNegOfAnticomm_symm_apply (J : AlmostComplexStructure E)
    (hJiso : ∀ v w : E, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ) (A : E →ₗ[ℝ] E)
    (hanti : ∀ v : E, A (J v) = -J (A v)) (μ : ℝ) (w : Module.End.eigenspace A (-μ)) :
    ((eigenspaceEquivNegOfAnticomm J hJiso A hanti μ).symm w : E) = -J w.1 := by
  rw [eigenspaceEquivNegOfAnticomm]; rfl

/-- **Half-dimension positive-definite subspace under strict complex positivity.** -/
theorem exists_posDef_subspace_two_mul_finrank_ge_of_add_comp_pos [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E) (H : LinearMap.BilinForm ℝ E)
    (hHsymm : ∀ v w : E, H v w = H w v) (hadd : ∀ v : E, v ≠ 0 → 0 < H v v + H (J v) (J v)) :
    ∃ W : Submodule ℝ E,
      Module.finrank ℝ E ≤ 2 * Module.finrank ℝ W ∧ ∀ v ∈ W, v ≠ 0 → 0 < H v v := by
  let T := bilinRieszOp H
  have hTsymm : T.IsSymmetric := fun u v ↦ by
    rw [inner_bilinRieszOp, hHsymm u v, real_inner_comm, inner_bilinRieszOp]
  let b := hTsymm.eigenvectorBasis rfl; let ev := hTsymm.eigenvalues rfl
  have hortho : ∀ (S : Set (Fin (Module.finrank ℝ E))) (v : E),
      v ∈ Submodule.span ℝ (b '' S) → ∀ i ∉ S, ⟪b i, v⟫_ℝ = 0 := fun S v hv i hi ↦ by
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv
    rintro _ ⟨j, hj, rfl⟩; rw [orthonormal_iff_ite.mp b.orthonormal i j]
    exact ite_eq_right_iff.mpr fun h ↦ (hi (h ▸ hj)).elim
  have hHdiag : ∀ v : E, H v v = ∑ i, ev i * ⟪b i, v⟫_ℝ ^ 2 := fun v ↦ by
    rw [← inner_bilinRieszOp H v v]
    have hTv : T v = ∑ i, (ev i * ⟪b i, v⟫_ℝ) • b i := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hTsymm.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]; rfl
    rw [hTv, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm]; ring
  let P : Submodule ℝ E := Submodule.span ℝ (b '' {i | 0 < ev i})
  let N : Submodule ℝ E := Submodule.span ℝ (b '' {i | ev i ≤ 0})
  have hPpos : ∀ v ∈ P, v ≠ 0 → 0 < H v v := fun v hvP hvne ↦ by
    rw [hHdiag v]; refine Finset.sum_pos' (fun i _ ↦ ?_) ?_
    · by_cases hi : 0 < ev i
      · exact mul_nonneg hi.le (sq_nonneg _)
      · rw [hortho _ v hvP i hi, sq, mul_zero, mul_zero]
    · by_contra! hall; apply hvne; rw [← b.sum_repr' v]
      have hz : ∀ i, ⟪b i, v⟫_ℝ = 0 := fun i ↦ by
        by_cases hi : 0 < ev i
        · exact sq_eq_zero_iff.mp (le_antisymm
            (nonpos_of_mul_nonpos_right (hall i (Finset.mem_univ i)) hi) (sq_nonneg _))
        · exact hortho _ v hvP i hi
      simp [hz]
  have hNnonpos : ∀ v ∈ N, H v v ≤ 0 := fun v hvN ↦ by
    rw [hHdiag v]; refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : ev i ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
    · rw [hortho _ v hvN i hi, sq, mul_zero, mul_zero]
  have hNdim := QuadraticForm.two_mul_finrank_le_of_add_comp_posDef H.toQuadraticMap J.toLinearMap
    (fun v hv ↦ by simpa using hadd v hv) hNnonpos
  have hsup : P ⊔ N = ⊤ := by
    rw [eq_top_iff]; intro v _; rw [← b.sum_repr' v]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hi : 0 < ev i
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, not_lt.mp hi, rfl⟩)
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [hsup, finrank_top] at hfin; exact ⟨P, by omega, hPpos⟩

private theorem norm_add_J_pos (J : AlmostComplexStructure E) {v : E} (hv : v ≠ 0) :
    0 < ⟪v, v⟫_ℝ + ⟪J v, J v⟫_ℝ := by
  have hJv : J v ≠ 0 := fun h0 ↦ hv <| by simpa using congrArg J h0
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact add_pos (pow_pos (norm_pos_iff.mpr hv) 2) (pow_pos (norm_pos_iff.mpr hJv) 2)
end InnerAntiInvolutive

section RealIrreduciblePositivity
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : Representation ℝ G E)
  (horth : ∀ g : G, ∀ v w : E, ⟪ρ g v, ρ g w⟫_ℝ = ⟪v, w⟫_ℝ) (J : AlmostComplexStructure E)
include horth

/-- **Pluriharmonic vanishing on `J`-invariant real-irreducible subrepresentations.** -/
theorem eq_zero_on_of_isAntiInvolutiveForm_of_isIrreducible
    (B : LinearMap.BilinForm ℝ E)
    (hBsymm : ∀ v w : E, B v w = B w v) (hBinv : ∀ g : G, ∀ v w : E, B (ρ g v) (ρ g w) = B v w)
    (hBanti : IsAntiInvolutiveForm J B) (W : Subrepresentation ρ) [W.toRepresentation.IsIrreducible]
    (hJW : ∀ v ∈ W.toSubmodule, J v ∈ W.toSubmodule)
    (v : E) (hv : v ∈ W.toSubmodule) (w : E) (hw : w ∈ W.toSubmodule) : B v w = 0 := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_bilin_eq_smul_inner_of_isIrreducible ρ horth B hBsymm hBinv W
  have : Nontrivial W.toSubmodule := nontrivial_of_isIrreducible_rep (ρ := W.toRepresentation)
  obtain ⟨u, huNe⟩ := exists_ne (0 : W.toSubmodule)
  have hsum := hBanti.add_apply_self u.1
  rw [hμ u.1 u.2 u.1 u.2, hμ (J u.1) (hJW u.1 u.2) (J u.1) (hJW u.1 u.2)] at hsum
  have hμ0 : μ = 0 :=
    (mul_eq_zero.mp (show μ * (⟪u.1, u.1⟫_ℝ + ⟪J u.1, J u.1⟫_ℝ) = 0 by linarith)).resolve_right
      (norm_add_J_pos J (fun h0 ↦ huNe (Subtype.ext h0))).ne'
  rw [hμ v hv w hw, hμ0, zero_mul]

/-- **Real-irreducible positivity criterion.** -/
theorem posDef_on_of_isIrreducible_of_add_comp_pos
    (H : LinearMap.BilinForm ℝ E)
    (hHsymm : ∀ v w : E, H v w = H w v) (hHinv : ∀ g : G, ∀ v w : E, H (ρ g v) (ρ g w) = H v w)
    (W : Subrepresentation ρ) [W.toRepresentation.IsIrreducible]
    (hJW : ∀ v ∈ W.toSubmodule, J v ∈ W.toSubmodule)
    (hadd : ∀ v ∈ W.toSubmodule, v ≠ 0 → 0 < H v v + H (J v) (J v)) :
    ∀ v ∈ W.toSubmodule, v ≠ 0 → 0 < H v v := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_bilin_eq_smul_inner_of_isIrreducible ρ horth H hHsymm hHinv W
  intro v hvW hvne; have hpos := hadd v hvW hvne
  rw [hμ v hvW v hvW, hμ (J v) (hJW v hvW) (J v) (hJW v hvW)] at hpos
  have hμpos : 0 < μ := pos_of_mul_pos_left
    (show 0 < μ * (⟪v, v⟫_ℝ + ⟪J v, J v⟫_ℝ) by linarith) (norm_add_J_pos J hvne).le
  rw [hμ v hvW v hvW, real_inner_self_eq_norm_sq]
  exact mul_pos hμpos (pow_pos (norm_pos_iff.mpr hvne) 2)

/-- **Global positivity over an `H`-orthogonal span of `J`-invariant real-irreducibles.** -/
theorem posDef_of_iSup_isIrreducible_of_add_comp_pos {ι : Type*}
    (H : LinearMap.BilinForm ℝ E)
    (hHsymm : ∀ v w : E, H v w = H w v) (hHinv : ∀ g : G, ∀ v w : E, H (ρ g v) (ρ g w) = H v w)
    (hadd : ∀ v : E, v ≠ 0 → 0 < H v v + H (J v) (J v))
    (W : ι → Subrepresentation ρ) [∀ i, (W i).toRepresentation.IsIrreducible]
    (hJW : ∀ i, ∀ v ∈ (W i).toSubmodule, J v ∈ (W i).toSubmodule)
    (hHortho : ∀ i j, i ≠ j → ∀ v ∈ (W i).toSubmodule, ∀ w ∈ (W j).toSubmodule, H v w = 0)
    (hspan : (⨆ i, (W i).toSubmodule) = ⊤) : ∀ v : E, v ≠ 0 → 0 < H v v := by
  classical
  intro v hvne
  obtain ⟨f, hfsum⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp'
    (fun i ↦ (W i).toSubmodule) v).mp (by rw [hspan]; trivial)
  have hfsum' : ∑ i ∈ f.support, (f i : E) = v := by simpa [DFinsupp.sum] using hfsum
  have hHsum : H v v = ∑ i ∈ f.support, H (f i : E) (f i : E) := by
    rw [← hfsum', map_sum]; simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single i
      (fun j _ hji ↦ hHortho j i hji (f j).1 (f j).2 (f i).1 (f i).2) (fun hni ↦ (hni hi).elim)
  rw [hHsum]
  have hpos_i : ∀ i, (f i : E) ≠ 0 → 0 < H (f i : E) (f i : E) := fun i hfi ↦
    posDef_on_of_isIrreducible_of_add_comp_pos ρ horth J H hHsymm hHinv (W i) (hJW i)
      (fun u _ hu ↦ hadd u hu) (f i).1 (f i).2 hfi
  have ⟨i, hi, hfi⟩ : ∃ i ∈ f.support, (f i : E) ≠ 0 := by
    by_contra! hall; exact hvne (by rw [← hfsum', Finset.sum_eq_zero hall])
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, hi, hpos_i i hfi⟩
  by_cases hfj : (f j : E) = 0
  · simp [hfj]
  · exact (hpos_i j hfj).le

/-- **Global positivity for `H = P + B` (positive-definite plus pluriharmonic).** -/
theorem posDef_add_isAntiInvolutiveForm_of_iSup_isIrreducible {ι : Type*}
    (P B : LinearMap.BilinForm ℝ E)
    (hPpos : ∀ v : E, v ≠ 0 → 0 < P v v) (hBanti : IsAntiInvolutiveForm J B)
    (hHsymm : ∀ v w : E, (P + B) v w = (P + B) w v)
    (hHinv : ∀ g : G, ∀ v w : E, (P + B) (ρ g v) (ρ g w) = (P + B) v w)
    (W : ι → Subrepresentation ρ) [∀ i, (W i).toRepresentation.IsIrreducible]
    (hJW : ∀ i, ∀ v ∈ (W i).toSubmodule, J v ∈ (W i).toSubmodule)
    (hHortho : ∀ i j, i ≠ j → ∀ v ∈ (W i).toSubmodule, ∀ w ∈ (W j).toSubmodule, (P + B) v w = 0)
    (hspan : (⨆ i, (W i).toSubmodule) = ⊤) : ∀ v : E, v ≠ 0 → 0 < (P + B) v v := by
  refine posDef_of_iSup_isIrreducible_of_add_comp_pos ρ horth J (P + B) hHsymm hHinv ?_ W hJW
    hHortho hspan
  intro v hvne; have hJvne : J v ≠ 0 := fun h0 ↦ hvne <| by simpa using congrArg J h0
  have hsum : (P + B) v v + (P + B) (J v) (J v) = P v v + P (J v) (J v) := by
    simp only [LinearMap.add_apply]; linarith [hBanti.add_apply_self v]
  rw [hsum]; exact add_pos (hPpos v hvne) (hPpos (J v) hJvne)
end RealIrreduciblePositivity
end AntiInvolutive

/-! ### Part 5: Non-vacuity and sharpness witnesses on `ℝ²` -/

section Witnesses
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private def stdJ2 : AlmostComplexStructure R2 where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 ![-v 1, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  square_neg := by ext v i; fin_cases i <;> simp

private def diagBilin2 (a b : ℝ) : LinearMap.BilinForm ℝ R2 where
  toFun u :=
    { toFun := fun v ↦ a * u 0 * v 0 + b * u 1 * v 1
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := by ext v; simp; ring
  map_smul' _ _ := by ext v; simp; ring

/-- Positive witness for `IsAntiInvolutiveForm`: `B(u, v) = u₀ v₀ - u₁ v₁` on `ℝ²`. -/
theorem exists_isAntiInvolutiveForm_witness :
    ∃ (J : AlmostComplexStructure (EuclideanSpace ℝ (Fin 2)))
      (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2))),
      B ≠ 0 ∧ (∀ v w, B v w = B w v) ∧ IsAntiInvolutiveForm J B := by
  refine ⟨stdJ2, diagBilin2 1 (-1), fun h0 ↦ ?_, fun u v ↦ by simp [diagBilin2]; ring, fun u v ↦ ?_⟩
  · have h := congrArg (fun M : LinearMap.BilinForm ℝ R2 ↦ M (WithLp.toLp 2 ![1, 0])
      (WithLp.toLp 2 ![1, 0])) h0
    simp [diagBilin2] at h
  · simp only [diagBilin2, stdJ2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring

/-- Negative witness for `IsAntiInvolutiveForm`: the Euclidean inner product on `ℝ²`. -/
theorem exists_not_isAntiInvolutiveForm_witness :
    ∃ (J : AlmostComplexStructure (EuclideanSpace ℝ (Fin 2)))
      (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ v w, B v w = B w v) ∧ ¬IsAntiInvolutiveForm J B := by
  refine ⟨stdJ2, diagBilin2 1 1, fun u v ↦ by simp [diagBilin2]; ring, fun hanti ↦ ?_⟩
  have h := hanti (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0])
  simp [diagBilin2, stdJ2] at h; linarith

/-- Active equivariant strict-local-minimum witness on `ℝ²`: `f(v) = ‖v‖²`. -/
theorem exists_equivariant_strictLocalMin_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ 2 f ∧ (∀ v, f (-v) = f v) ∧ fderiv ℝ f 0 = 0 ∧
      (∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ f) 0 v v) ∧
      (∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), y ≠ 0 → f 0 < f y) := by
  let f : R2 → ℝ := fun v ↦ ‖v‖ ^ 2
  have hf_eq : f = fun v ↦ ⟪v, v⟫_ℝ := funext fun v ↦ (real_inner_self_eq_norm_sq v).symm
  have hfC2 : ContDiff ℝ 2 f := hf_eq ▸ ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id
  let L : R2 →L[ℝ] (R2 →L[ℝ] ℝ) := (2 : ℝ) • innerSL ℝ
  have hfd : ∀ x : R2, fderiv ℝ f x = L x := fun x ↦ by
    have hd : HasFDerivAt (fun v : R2 ↦ ⟪v, v⟫_ℝ) _ x :=
      HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id x) (hasFDerivAt_id x)
    rw [hf_eq, hd.fderiv]; ext v
    change ⟪x, v⟫_ℝ + ⟪v, x⟫_ℝ = (2 : ℝ) * ⟪x, v⟫_ℝ; rw [real_inner_comm v x]; ring
  have hcrit : fderiv ℝ f 0 = 0 := by simp [hfd 0]
  have hD2 : fderiv ℝ (fderiv ℝ f) 0 = L := by rw [funext hfd]; exact L.fderiv
  have hpos : ∀ v : R2, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v := fun v hv ↦ by
    rw [hD2]; change 0 < (2 : ℝ) * ⟪v, v⟫_ℝ; rw [real_inner_self_eq_norm_sq]
    exact mul_pos two_pos (pow_pos (norm_pos_iff.mpr hv) 2)
  exact ⟨f, hfC2, fun v ↦ by simp [f], hcrit, hpos,
    eventually_lt_of_posDef_fderiv_fderiv hfC2.contDiffAt hcrit hpos⟩

/-- Sharpness counterexample: dropping real irreducibility allows `0 < H v v + H (J v) (J v)`
without `H` being positive definite (`H(u, v) = 3 u₀ v₀ - u₁ v₁` on `ℝ²`). -/
theorem exists_reducible_nonPosDef_counterexample :
    ∃ (J : AlmostComplexStructure (EuclideanSpace ℝ (Fin 2)))
      (H : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ v w, H v w = H w v) ∧ (∀ v ≠ 0, 0 < H v v + H (J v) (J v)) ∧
      ∃ v ≠ 0, H v v < 0 := by
  refine ⟨stdJ2, diagBilin2 3 (-1), fun u v ↦ by simp [diagBilin2]; ring, fun v hv ↦ ?_,
    ⟨WithLp.toLp 2 ![0, 1], fun h0 ↦ by have := congrArg (fun v : R2 ↦ v 1) h0; simp at this,
      by simp [diagBilin2]⟩⟩
  have hsum : diagBilin2 3 (-1) v v + diagBilin2 3 (-1) (stdJ2 v) (stdJ2 v) =
      2 * (v 0 ^ 2 + v 1 ^ 2) := by
    simp only [diagBilin2, stdJ2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [hsum]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1 <;> nlinarith [sq_pos_of_ne_zero ‹_›, sq_nonneg (v 0), sq_nonneg (v 1)]
end Witnesses
end TauCeti
