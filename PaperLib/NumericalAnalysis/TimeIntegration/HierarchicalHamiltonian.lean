module

public import PaperLib.NumericalAnalysis.TimeIntegration.HierarchicalSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricComposition
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Hierarchical Hamiltonians, Analytic Order, and Implicit Midpoint Symplecticity

Hamiltonian-level theory for $d$-level hierarchical splitting integrators on Hilbert block phase
spaces `(WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))`, bridging scalar Hamiltonians
$H(q, p) = \sum_{i < d} K_i(q_0, \dots, q_{i-1}, p_i) + V(q)$ directly to Fréchet symplecticity
under $C^2$ regularity and analytic local truncation orders $2$, $4$, and $2(m + 1)$ under
$C^\infty$ regularity, together with general Hilbert-space Fréchet symplecticity of the implicit
midpoint method for arbitrary $C^2$ Hamiltonians.

## Main declarations

* `HierarchicalSplitting.stdHamVec`, `HierarchicalSplitting.stdSymplecticForm_stdHamVec`,
  `HierarchicalSplitting.stdHamVec_eq_hamiltonianVectorField`: Hilbert-space canonical Hamiltonian
  vector field via Riesz duality and finite-dimensional identification with `TauCeti`.
* `HierarchicalSplitting.IsHierarchicalKinetic`, `HierarchicalSplitting.hierarchicalKineticGp`,
  `HierarchicalSplitting.hierarchicalKineticGq`, `HierarchicalSplitting.hierarchicalPotentialGV`,
  `HierarchicalSplitting.hierarchicalHamiltonian`, `HierarchicalSplitting.hierarchicalHamVec`,
  `HierarchicalSplitting.hierarchicalHamVec_eq_stdHamVec`,
  `HierarchicalSplitting.hierarchicalHamVec_eq_hamiltonianVectorField`,
  `HierarchicalSplitting.IsHierarchicalKinetic.isHierarchicalGradient`: scalar hierarchical
  Hamiltonians, partial gradients, and unconditional strict-hierarchy inheritance.
* `IsHierarchicalKinetic.isSymplecticFDerivAt_kineticEulerStepLp_of_contDiffAt`,
  `IsHierarchicalKinetic.isSymplecticFDerivAt_kineticEulerStepLp_of_contDiff`,
  `isSymplecticFDerivAt_potentialKickStepLp_of_contDiffAt`,
  `isSymplecticFDerivAt_potentialKickStepLp_of_contDiff`,
  `IsHierarchicalKinetic.isSymplecticFDerivAt_hierarchicalSplittingStepLp_of_contDiff`,
  `IsHierarchicalKinetic.isSymplecticFDerivAt_yoshidaTripleStep_of_contDiff`: Fréchet
  symplecticity directly from $C^2$ regularity of $K_i$ and $V$.
* `contDiff_hierarchicalSplittingStepLp`, `hierarchicalSplittingStepLp_zero`,
  `IsHierarchicalKinetic.hierarchicalSplittingStepLp_neg_comp`,
  `hasDerivAt_hierarchicalSplittingStepLp_zero`,
  `hasSmoothLocalOrderFor_one_of_hasDerivAt_zero`,
  `hasSmoothLocalOrderFor_one_hierarchicalSplittingStepLp`,
  `IsHierarchicalKinetic.hasSmoothLocalOrderFor_two_hierarchicalSplittingStepLp`,
  `yoshidaTripleStep_eq_composeStep`,
  `IsHierarchicalKinetic.hasSmoothLocalOrderFor_four_yoshidaTripleStep`,
  `IsHierarchicalKinetic.hasSmoothLocalOrderFor_iteratedYoshida`: $C^\infty$ smoothness,
  consistency, and analytic orders $2$, $4$, and $2(m + 1)$.
* `stdSymplecticForm_eq_pairingSymplecticForm`, `isSymplecticLinear_of_implicitMidpoint_fderiv`,
  `isSymplecticFDerivAt_implicitMidpoint_of_contDiffAt`,
  `isSymplecticFDerivAt_implicitMidpoint_hamiltonianVectorField`,
  `hierarchicalHamiltonian_twoLevel_witness`: Hilbert-space implicit midpoint symplecticity and
  concrete non-separable $2$-level curved witness.
-/

public section

open scoped ContDiff InnerProductSpace Topology

namespace HierarchicalSplitting

/-! ### 1. Hilbert-Space Hamiltonian Vector Field and Hierarchical Hamiltonians -/

section HilbertHamiltonianVectorField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Canonical Hamiltonian vector field $X_H(z) = (\nabla_p H(z), -\nabla_q H(z))$ on any real
Hilbert phase space `E × E`, defined via Riesz duality without requiring finite dimensionality. -/
noncomputable def stdHamVec (H : E × E → ℝ) (z : E × E) : E × E :=
  ((InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ E E)),
    -(InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ E E)))

theorem stdHamVec_def (H : E × E → ℝ) (z : E × E) :
    stdHamVec H z =
      ((InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ E E)),
        -(InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ E E))) := by rfl

@[simp, grind =] theorem stdHamVec_fst (H : E × E → ℝ) (z : E × E) :
    (stdHamVec H z).1 =
      (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ E E)) := by rfl

@[simp, grind =] theorem stdHamVec_snd (H : E × E → ℝ) (z : E × E) :
    (stdHamVec H z).2 =
      -(InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ E E)) := by rfl

private noncomputable def stdSymplecticDualInv : StrongDual ℝ (E × E) →L[ℝ] (E × E) :=
  let toE : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  let compInr : StrongDual ℝ (E × E) →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)
  let compInl : StrongDual ℝ (E × E) →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
  (toE.comp compInr).prod (-(toE.comp compInl))

private lemma stdHamVec_eq_dualInv (H : E × E → ℝ) (z : E × E) :
    stdHamVec H z = stdSymplecticDualInv (fderiv ℝ H z) := by rfl

private lemma stdSymplecticForm_dualInv (φ : StrongDual ℝ (E × E)) (v : E × E) :
    TauCeti.stdSymplecticForm (stdSymplecticDualInv φ) v = φ v := by
  rw [TauCeti.stdSymplecticForm_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (φ.comp (ContinuousLinearMap.inr ℝ E E)), v.2⟫_ℝ -
    ⟪-(InnerProductSpace.toDual ℝ E).symm (φ.comp (ContinuousLinearMap.inl ℝ E E)), v.1⟫_ℝ = φ v
  rw [inner_neg_left, sub_neg_eq_add, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ← map_add]
  congr 1; ext <;> simp

/-- Contraction identity $\omega_0(X_H(z), v) = D H(z)(v)$ on any real Hilbert phase space. -/
theorem stdSymplecticForm_stdHamVec (H : E × E → ℝ) (z v : E × E) :
    TauCeti.stdSymplecticForm (stdHamVec H z) v = fderiv ℝ H z v :=
  stdSymplecticForm_dualInv (fderiv ℝ H z) v

/-- On any finite-dimensional real inner product space, `stdHamVec H` coincides identically with
`TauCeti.stdSymplecticForm.hamiltonianVectorField H`. -/
theorem stdHamVec_eq_hamiltonianVectorField [FiniteDimensional ℝ E] (H : E × E → ℝ) (z : E × E) :
    stdHamVec H z = TauCeti.stdSymplecticForm.hamiltonianVectorField H z := by
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  exact stdSymplecticForm_stdHamVec H z

private lemma contDiff_stdHamVec {H : E × E → ℝ} {n : WithTop ℕ∞}
    (hH : ContDiff ℝ (n + 1) H) : ContDiff ℝ n (stdHamVec H) := by
  have hfun : stdHamVec H = fun w ↦ stdSymplecticDualInv (fderiv ℝ H w) :=
    funext (stdHamVec_eq_dualInv H)
  rw [hfun]
  exact stdSymplecticDualInv.contDiff.comp (hH.fderiv_right le_rfl)

private lemma hasFDerivAt_stdHamVec_of_contDiffAt {H : E × E → ℝ} {z : E × E}
    (hH : ContDiffAt ℝ 2 H z) :
    HasFDerivAt (stdHamVec H) (stdSymplecticDualInv.comp (fderiv ℝ (fderiv ℝ H) z)) z := by
  have hfun : stdHamVec H = fun w ↦ stdSymplecticDualInv (fderiv ℝ H w) :=
    funext (stdHamVec_eq_dualInv H)
  have hfd : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [hfun]
  exact stdSymplecticDualInv.hasFDerivAt.comp z hfd.hasFDerivAt

private lemma apply_fderiv_stdHamVec_add {H : E × E → ℝ} {z : E × E}
    (hH : ContDiffAt ℝ 2 H z) (u v : E × E) :
    TauCeti.stdSymplecticForm (fderiv ℝ (stdHamVec H) z u) v +
      TauCeti.stdSymplecticForm u (fderiv ℝ (stdHamVec H) z v) = 0 := by
  have hfd := (hasFDerivAt_stdHamVec_of_contDiffAt hH).fderiv
  have hskew : ∀ a b : E × E, TauCeti.stdSymplecticForm a b = -TauCeti.stdSymplecticForm b a := by
    intro a b
    rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply,
      real_inner_comm b.1 a.2, real_inner_comm b.2 a.1]
    ring
  have h1 : TauCeti.stdSymplecticForm (fderiv ℝ (stdHamVec H) z u) v =
      fderiv ℝ (fderiv ℝ H) z u v := by
    rw [hfd, ContinuousLinearMap.comp_apply, stdSymplecticForm_dualInv]
  have h2 : TauCeti.stdSymplecticForm u (fderiv ℝ (stdHamVec H) z v) =
      -(fderiv ℝ (fderiv ℝ H) z v u) := by
    rw [hskew, hfd, ContinuousLinearMap.comp_apply, stdSymplecticForm_dualInv]
  have hsymm : fderiv ℝ (fderiv ℝ H) z u v = fderiv ℝ (fderiv ℝ H) z v u :=
    hH.isSymmSndFDerivAt (by simp) u v
  linarith

end HilbertHamiltonianVectorField

section HierarchicalHamiltonianDefs

/-- A family of kinetic energy summands $K_0, \dots, K_{d-1}$ on block phase space
`(WithLp 2 (Fin d → F)) × (WithLp 2 (Fin d → F))` is *strictly hierarchical* if each $K_i(q, p)$
depends solely on the strictly preceding coordinate blocks $q_{< i}$ and the $i$-th momentum block
$p_i$. -/
def IsHierarchicalKinetic {F : Type*} {d : ℕ}
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ) : Prop :=
  ∀ (i : Fin d) (q q' p p' : WithLp 2 (Fin d → F)),
    (∀ k : Fin d, k < i → q'.ofLp k = q.ofLp k) →
    p'.ofLp i = p.ofLp i →
    K i (q', p') = K i (q, p)

theorem isHierarchicalKinetic_def {F : Type*} {d : ℕ}
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ) :
    IsHierarchicalKinetic K =
      (∀ (i : Fin d) (q q' p p' : WithLp 2 (Fin d → F)),
        (∀ k : Fin d, k < i → q'.ofLp k = q.ofLp k) →
        p'.ofLp i = p.ofLp i → K i (q', p') = K i (q, p)) := by rfl

theorem isHierarchicalKinetic_iff {F : Type*} {d : ℕ}
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ} :
    IsHierarchicalKinetic K ↔
      ∀ (i : Fin d) (q q' p p' : WithLp 2 (Fin d → F)),
        (∀ k : Fin d, k < i → q'.ofLp k = q.ofLp k) →
        p'.ofLp i = p.ofLp i → K i (q', p') = K i (q, p) := by exact Iff.rfl

/-- Total hierarchical Hamiltonian $H(q, p) = \sum_{i < d} K_i(q, p) + V(q)$. -/
def hierarchicalHamiltonian {F : Type*} {d : ℕ}
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (V : WithLp 2 (Fin d → F) → ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) : ℝ :=
  (∑ i : Fin d, K i z) + V z.1

theorem hierarchicalHamiltonian_def {F : Type*} {d : ℕ}
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (V : WithLp 2 (Fin d → F) → ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    hierarchicalHamiltonian K V z = (∑ i : Fin d, K i z) + V z.1 := by rfl

theorem hierarchicalHamiltonian_apply {F : Type*} {d : ℕ}
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (V : WithLp 2 (Fin d → F) → ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    hierarchicalHamiltonian K V z = (∑ i : Fin d, K i z) + V z.1 := by rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {d : ℕ}

/-- Momentum partial gradient $\nabla_p K_i(q, p)$ extracted as a block vector in `Fin d → F`. -/
noncomputable def hierarchicalKineticGp
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (i : Fin d) (q p : Fin d → F) : Fin d → F :=
  (gradient (fun p' : WithLp 2 (Fin d → F) ↦ K i (WithLp.toLp 2 q, p')) (WithLp.toLp 2 p)).ofLp

theorem hierarchicalKineticGp_def
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (i : Fin d) (q p : Fin d → F) :
    hierarchicalKineticGp K i q p =
      (gradient (fun p' : WithLp 2 (Fin d → F) ↦ K i (WithLp.toLp 2 q, p'))
        (WithLp.toLp 2 p)).ofLp := by rfl

theorem hierarchicalKineticGp_apply
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (i : Fin d) (q p : Fin d → F) :
    hierarchicalKineticGp K i q p =
      (gradient (fun p' : WithLp 2 (Fin d → F) ↦ K i (WithLp.toLp 2 q, p'))
        (WithLp.toLp 2 p)).ofLp := by rfl

/-- Coordinate partial gradient $\nabla_q K_i(q, p)$ extracted as a block vector in `Fin d → F`. -/
noncomputable def hierarchicalKineticGq
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (i : Fin d) (q p : Fin d → F) : Fin d → F :=
  (gradient (fun q' : WithLp 2 (Fin d → F) ↦ K i (q', WithLp.toLp 2 p)) (WithLp.toLp 2 q)).ofLp

theorem hierarchicalKineticGq_def
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (i : Fin d) (q p : Fin d → F) :
    hierarchicalKineticGq K i q p =
      (gradient (fun q' : WithLp 2 (Fin d → F) ↦ K i (q', WithLp.toLp 2 p))
        (WithLp.toLp 2 q)).ofLp := by rfl

theorem hierarchicalKineticGq_apply
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (i : Fin d) (q p : Fin d → F) :
    hierarchicalKineticGq K i q p =
      (gradient (fun q' : WithLp 2 (Fin d → F) ↦ K i (q', WithLp.toLp 2 p))
        (WithLp.toLp 2 q)).ofLp := by rfl

/-- Potential gradient $\nabla V(q)$ extracted as a block vector in `Fin d → F`. -/
noncomputable def hierarchicalPotentialGV
    (V : WithLp 2 (Fin d → F) → ℝ) (q : Fin d → F) : Fin d → F :=
  (gradient V (WithLp.toLp 2 q)).ofLp

theorem hierarchicalPotentialGV_def (V : WithLp 2 (Fin d → F) → ℝ) (q : Fin d → F) :
    hierarchicalPotentialGV V q = (gradient V (WithLp.toLp 2 q)).ofLp := by rfl

theorem hierarchicalPotentialGV_apply
    (V : WithLp 2 (Fin d → F) → ℝ) (q : Fin d → F) :
    hierarchicalPotentialGV V q = (gradient V (WithLp.toLp 2 q)).ofLp := by rfl

/-- Canonical Hamiltonian vector field assembled from the hierarchical partial gradients:
$X_H(q, p) = \bigl(\sum_i \nabla_p K_i(q, p),\, -\sum_i \nabla_q K_i(q, p) - \nabla V(q)\bigr)$. -/
noncomputable def hierarchicalHamVec
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (V : WithLp 2 (Fin d → F) → ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) :=
  (WithLp.toLp 2 (∑ i : Fin d, hierarchicalKineticGp K i z.1.ofLp z.2.ofLp),
    -WithLp.toLp 2 (∑ i : Fin d, hierarchicalKineticGq K i z.1.ofLp z.2.ofLp +
      hierarchicalPotentialGV V z.1.ofLp))

theorem hierarchicalHamVec_def
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (V : WithLp 2 (Fin d → F) → ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    hierarchicalHamVec K V z =
      (WithLp.toLp 2 (∑ i : Fin d, hierarchicalKineticGp K i z.1.ofLp z.2.ofLp),
        -WithLp.toLp 2 (∑ i : Fin d, hierarchicalKineticGq K i z.1.ofLp z.2.ofLp +
          hierarchicalPotentialGV V z.1.ofLp)) := by rfl

@[simp, grind =] theorem hierarchicalHamVec_fst
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (V : WithLp 2 (Fin d → F) → ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    (hierarchicalHamVec K V z).1 =
      WithLp.toLp 2 (∑ i : Fin d, hierarchicalKineticGp K i z.1.ofLp z.2.ofLp) := by rfl

@[simp, grind =] theorem hierarchicalHamVec_snd
    (K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ)
    (V : WithLp 2 (Fin d → F) → ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    (hierarchicalHamVec K V z).2 =
      -WithLp.toLp 2 (∑ i : Fin d, hierarchicalKineticGq K i z.1.ofLp z.2.ofLp +
        hierarchicalPotentialGV V z.1.ofLp) := by rfl

private lemma partialGradients_eq_stdHamVec
    {f : (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)} (hf : DifferentiableAt ℝ f z) :
    (gradient (fun p' ↦ f (z.1, p')) z.2, -gradient (fun q' ↦ f (q', z.2)) z.1) =
      stdHamVec f z := by
  have hf_q : HasFDerivAt (fun q' ↦ f (q', z.2))
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ _ _)) z.1 :=
    hf.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hf_p : HasFDerivAt (fun p' ↦ f (z.1, p'))
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ _ _)) z.2 :=
    hf.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  apply Prod.ext
  · apply (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).injective
    simp only [toDual_gradient, stdHamVec_fst, LinearIsometryEquiv.apply_symm_apply, hf_p.fderiv]
  · rw [stdHamVec_snd]
    apply congrArg Neg.neg
    apply (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).injective
    simp only [toDual_gradient, LinearIsometryEquiv.apply_symm_apply, hf_q.fderiv]

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
private lemma toLp_sum_eq {ι : Type*} (s : Finset ι) (g : ι → Fin d → F) :
    WithLp.toLp 2 (∑ i ∈ s, g i) = ∑ i ∈ s, WithLp.toLp 2 (g i) := by
  ext k
  simp [Finset.sum_apply]

/-- On any real Hilbert block phase space, `hierarchicalHamVec K V z` coincides with
`stdHamVec (hierarchicalHamiltonian K V) z` whenever each $K_i$ is differentiable at $z$ and
$V$ is differentiable at $z.1$. -/
theorem hierarchicalHamVec_eq_stdHamVec
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    {z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)}
    (hK : ∀ i : Fin d, DifferentiableAt ℝ (K i) z)
    (hV : DifferentiableAt ℝ V z.1) :
    hierarchicalHamVec K V z = stdHamVec (hierarchicalHamiltonian K V) z := by
  let fstL := ContinuousLinearMap.fst ℝ (WithLp 2 (Fin d → F)) (WithLp 2 (Fin d → F))
  let inlL := ContinuousLinearMap.inl ℝ (WithLp 2 (Fin d → F)) (WithLp 2 (Fin d → F))
  let inrL := ContinuousLinearMap.inr ℝ (WithLp 2 (Fin d → F)) (WithLp 2 (Fin d → F))
  have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin d, K i w) (∑ i : Fin d, fderiv ℝ (K i) z) z :=
    HasFDerivAt.fun_sum fun i _ ↦ (hK i).hasFDerivAt
  have hV_comp : HasFDerivAt
      (fun w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦ V w.1)
      ((fderiv ℝ V z.1).comp fstL) z :=
    hV.hasFDerivAt.comp z hasFDerivAt_fst
  have hH_fd : fderiv ℝ (hierarchicalHamiltonian K V) z =
      (∑ i : Fin d, fderiv ℝ (K i) z) + (fderiv ℝ V z.1).comp fstL :=
    (hsum.add hV_comp).fderiv
  have hV_dual :
      stdSymplecticDualInv ((fderiv ℝ V z.1).comp fstL) =
        (0, -gradient V z.1) := by
    apply Prod.ext
    · change (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).symm
        (((fderiv ℝ V z.1).comp fstL).comp inrL) = 0
      have h0 : ((fderiv ℝ V z.1).comp fstL).comp inrL = 0 := by
        ext v
        simp [fstL, inrL]
      rw [h0, map_zero]
    · change -(InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).symm
        (((fderiv ℝ V z.1).comp fstL).comp inlL) = -gradient V z.1
      have h1 : ((fderiv ℝ V z.1).comp fstL).comp inlL = fderiv ℝ V z.1 := by
        ext v
        simp [fstL, inlL]
      rw [h1]
      apply congrArg Neg.neg
      apply (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).injective
      simp [toDual_gradient]
  rw [stdHamVec_eq_dualInv, hH_fd, map_add, map_sum, hV_dual]
  have hterm : ∀ i : Fin d,
      stdSymplecticDualInv (fderiv ℝ (K i) z) =
        (WithLp.toLp 2 (hierarchicalKineticGp K i z.1.ofLp z.2.ofLp),
          -WithLp.toLp 2 (hierarchicalKineticGq K i z.1.ofLp z.2.ofLp)) := fun i ↦ by
    rw [← stdHamVec_eq_dualInv, ← partialGradients_eq_stdHamVec (hK i)]
    rfl
  simp_rw [hterm]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, add_zero, hierarchicalHamVec_fst, toLp_sum_eq]
  · simp only [Prod.snd_add, Prod.snd_sum, hierarchicalHamVec_snd, hierarchicalPotentialGV_apply,
      WithLp.toLp_ofLp, Finset.sum_neg_distrib]
    ext k
    simp [PiLp.add_apply, PiLp.neg_apply]
    abel

/-- On any finite-dimensional real inner product space, `hierarchicalHamVec K V z` coincides
identically with `TauCeti.stdSymplecticForm.hamiltonianVectorField` of
`hierarchicalHamiltonian K V` at $z$. -/
theorem hierarchicalHamVec_eq_hamiltonianVectorField [FiniteDimensional ℝ F]
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    {z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)}
    (hK : ∀ i : Fin d, DifferentiableAt ℝ (K i) z)
    (hV : DifferentiableAt ℝ V z.1) :
    hierarchicalHamVec K V z =
      TauCeti.stdSymplecticForm.hamiltonianVectorField (hierarchicalHamiltonian K V) z := by
  rw [hierarchicalHamVec_eq_stdHamVec hK hV, stdHamVec_eq_hamiltonianVectorField]

private lemma ofLp_gradient_eq_zero_of_const_along_single
    {f : WithLp 2 (Fin d → F) → ℝ} {x : WithLp 2 (Fin d → F)} {k : Fin d}
    (hconst : ∀ (v : F) (t : ℝ), f (x + t • WithLp.toLp 2 (Pi.single k v)) = f x) :
    (gradient f x).ofLp k = 0 := by
  classical
  by_cases hf : DifferentiableAt ℝ f x
  · let v : F := (gradient f x).ofLp k
    let e : WithLp 2 (Fin d → F) := WithLp.toLp 2 (Pi.single k v)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
    have hd1 : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (fderiv ℝ f x e) 0 :=
      hf'.comp_hasDerivAt 0 hline
    have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) 0 0 := by
      have hc : (fun t : ℝ ↦ f (x + t • e)) = fun _ ↦ f x := funext (hconst v)
      rw [hc]; exact hasDerivAt_const 0 _
    have hzero : fderiv ℝ f x e = 0 := hd1.unique hd0
    rw [← inner_gradient_left, PiLp.inner_apply] at hzero
    have hsum_single : ∑ j : Fin d, ⟪(gradient f x).ofLp j, e.ofLp j⟫_ℝ = ⟪v, v⟫_ℝ := by
      rw [Finset.sum_eq_single k]
      · simp [e, v]
      · intro j _ hjk; simp [e, Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum_single, inner_self_eq_zero] at hzero
    exact hzero
  · rw [gradient_eq_zero_of_not_differentiableAt hf]; rfl

private lemma gradient_eq_of_shift_invariant
    {f : WithLp 2 (Fin d → F) → ℝ} {x y : WithLp 2 (Fin d → F)}
    (hshift : ∀ w : WithLp 2 (Fin d → F), f (w + (y - x)) = f w) :
    gradient f y = gradient f x := by
  have hfun : (fun w : WithLp 2 (Fin d → F) ↦ f (w + (y - x))) = f := funext hshift
  have hfd : fderiv ℝ f y = fderiv ℝ f x := by
    have hy : y = x + (y - x) := by abel
    rw [hy, ← fderiv_comp_add_right (y - x)]
    exact congrFun (congrArg (fderiv ℝ) hfun) x
  apply (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).injective
  rw [toDual_gradient, toDual_gradient, hfd]

/-- Every strictly hierarchical kinetic energy family $K$ unconditionally induces strictly
hierarchical partial gradients `(hierarchicalKineticGp K, hierarchicalKineticGq K)` without
requiring any smoothness hypothesis. -/
theorem IsHierarchicalKinetic.isHierarchicalGradient
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    (hK : IsHierarchicalKinetic K) :
    IsHierarchicalGradient (hierarchicalKineticGp K) (hierarchicalKineticGq K) := by
  classical
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro q p k hki
    exact ofLp_gradient_eq_zero_of_const_along_single fun v t ↦
      hK i (WithLp.toLp 2 q) (WithLp.toLp 2 q) (WithLp.toLp 2 p) _ (fun _ _ ↦ rfl) (by
        simp only [PiLp.add_apply, PiLp.smul_apply, Pi.single_eq_of_ne hki.symm, smul_zero,
          add_zero])
  · intro q p k hik
    exact ofLp_gradient_eq_zero_of_const_along_single fun v t ↦
      hK i (WithLp.toLp 2 q) _ (WithLp.toLp 2 p) (WithLp.toLp 2 p) (fun j hji ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply,
          Pi.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le hji hik)), smul_zero, add_zero]) rfl
  · intro q q' p p' hq hp
    constructor
    · have hf_eq : (fun p1 : WithLp 2 (Fin d → F) ↦ K i (WithLp.toLp 2 q', p1)) =
          (fun p1 : WithLp 2 (Fin d → F) ↦ K i (WithLp.toLp 2 q, p1)) :=
        funext fun p1 ↦ hK i (WithLp.toLp 2 q) (WithLp.toLp 2 q') p1 p1 hq rfl
      have hgrad := gradient_eq_of_shift_invariant
        (f := fun p1 : WithLp 2 (Fin d → F) ↦ K i (WithLp.toLp 2 q, p1))
        (x := WithLp.toLp 2 p) (y := WithLp.toLp 2 p') fun p1 ↦
          hK i (WithLp.toLp 2 q) (WithLp.toLp 2 q) p1 _ (fun _ _ ↦ rfl) (by simp [hp])
      simpa only [hierarchicalKineticGp_apply, hf_eq] using congrArg WithLp.ofLp hgrad
    · have hg_eq : (fun q1 : WithLp 2 (Fin d → F) ↦ K i (q1, WithLp.toLp 2 p')) =
          (fun q1 : WithLp 2 (Fin d → F) ↦ K i (q1, WithLp.toLp 2 p)) :=
        funext fun q1 ↦ hK i q1 q1 (WithLp.toLp 2 p) (WithLp.toLp 2 p') (fun _ _ ↦ rfl) hp
      have hgrad := gradient_eq_of_shift_invariant
        (f := fun q1 : WithLp 2 (Fin d → F) ↦ K i (q1, WithLp.toLp 2 p))
        (x := WithLp.toLp 2 q) (y := WithLp.toLp 2 q') fun q1 ↦
          hK i q1 _ (WithLp.toLp 2 p) (WithLp.toLp 2 p) (fun k hki ↦ by simp [hq k hki]) rfl
      simpa only [hierarchicalKineticGq_apply, hg_eq] using congrArg WithLp.ofLp hgrad

end HierarchicalHamiltonianDefs

/-! ### 2. Fréchet Symplecticity from $C^2$ Regularity -/

section SymplecticFromContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {d : ℕ}

/-- Local Fréchet symplecticity of the $i$-th hierarchical kinetic Euler sub-step
`kineticEulerStepLp` directly from $C^2$ regularity of $K_i$ at $z$. -/
theorem IsHierarchicalKinetic.isSymplecticFDerivAt_kineticEulerStepLp_of_contDiffAt
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    (hK : IsHierarchicalKinetic K) {i : Fin d}
    {z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)}
    (hKd : ContDiffAt ℝ 2 (K i) z) (τ : ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt
      (kineticEulerStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K) i τ) z := by
  let X := stdHamVec (K i)
  have hX_fd : HasFDerivAt X (fderiv ℝ X z) z :=
    (hasFDerivAt_stdHamVec_of_contDiffAt hKd).differentiableAt.hasFDerivAt
  let DX := fderiv ℝ X z
  let DGp : (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) →L[ℝ] WithLp 2 (Fin d → F) :=
    (ContinuousLinearMap.fst ℝ _ _).comp DX
  let DGq : (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) →L[ℝ] WithLp 2 (Fin d → F) :=
    -((ContinuousLinearMap.snd ℝ _ _).comp DX)
  have hEvDiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (K i) w :=
    (hKd.eventually (by norm_num)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hGp_ev :
      (fun w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦
        WithLp.toLp 2 (hierarchicalKineticGp K i w.1.ofLp w.2.ofLp)) =ᶠ[𝓝 z] fun w ↦ (X w).1 :=
    hEvDiff.mono fun w hw ↦ by
      simpa [X, hierarchicalKineticGp_apply] using
        congrArg Prod.fst (partialGradients_eq_stdHamVec hw)
  have hGq_ev :
      (fun w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦
        WithLp.toLp 2 (hierarchicalKineticGq K i w.1.ofLp w.2.ofLp)) =ᶠ[𝓝 z] fun w ↦ -(X w).2 :=
    hEvDiff.mono fun w hw ↦ by
      simpa [X, hierarchicalKineticGq_apply] using
        congrArg (fun u : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦ -u.2)
          (partialGradients_eq_stdHamVec hw)
  have hDGp := (hasFDerivAt_fst.comp z hX_fd).congr_of_eventuallyEq hGp_ev
  have hDGq := (hasFDerivAt_snd.comp z hX_fd).neg.congr_of_eventuallyEq hGq_ev
  have hG := hK.isHierarchicalGradient
  have hGp_supp :
      ∀ (u : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) (k : Fin d),
        k ≠ i → (DGp u).ofLp k = 0 := by
    intro u k hki
    have hcomp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ F) k).hasFDerivAt.comp z hDGp
    have hzero_fun : (fun w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦
        (WithLp.toLp 2 (hierarchicalKineticGp K i w.1.ofLp w.2.ofLp)).ofLp k) = fun _ ↦ 0 :=
      funext fun w ↦ (hG i).1 w.1.ofLp w.2.ofLp k hki
    have hconst : HasFDerivAt (𝕜 := ℝ) (fun w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦
        (WithLp.toLp 2 (hierarchicalKineticGp K i w.1.ofLp w.2.ofLp)).ofLp k) 0 z := by
      rw [hzero_fun]; exact hasFDerivAt_const (0 : F) z
    exact congrFun (congrArg DFunLike.coe (hcomp.unique hconst)) u
  have hGq_supp :
      ∀ u : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F), (DGq u).ofLp i = 0 := by
    intro u
    have hcomp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ F) i).hasFDerivAt.comp z hDGq
    have hzero_fun : (fun w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦
        (WithLp.toLp 2 (hierarchicalKineticGq K i w.1.ofLp w.2.ofLp)).ofLp i) = fun _ ↦ 0 :=
      funext fun w ↦ (hG i).2.1 w.1.ofLp w.2.ofLp i le_rfl
    have hconst : HasFDerivAt (𝕜 := ℝ) (fun w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F) ↦
        (WithLp.toLp 2 (hierarchicalKineticGq K i w.1.ofLp w.2.ofLp)).ofLp i) 0 z := by
      rw [hzero_fun]; exact hasFDerivAt_const (0 : F) z
    exact congrFun (congrArg DFunLike.coe (hcomp.unique hconst)) u
  have h_schwarz : ∀ u v : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F),
      ⟪DGp u, v.2⟫_ℝ - ⟪u.1, DGq v⟫_ℝ = ⟪DGp v, u.2⟫_ℝ - ⟪v.1, DGq u⟫_ℝ := by
    intro u v
    have hsym := apply_fderiv_stdHamVec_add hKd u v
    rw [TauCeti.stdSymplecticForm_apply, TauCeti.stdSymplecticForm_apply] at hsym
    change ⟪(DX u).1, v.2⟫_ℝ - ⟪(DX u).2, v.1⟫_ℝ +
      (⟪u.1, (DX v).2⟫_ℝ - ⟪u.2, (DX v).1⟫_ℝ) = 0 at hsym
    change ⟪(DX u).1, v.2⟫_ℝ - ⟪u.1, -(DX v).2⟫_ℝ = ⟪(DX v).1, u.2⟫_ℝ - ⟪v.1, -(DX u).2⟫_ℝ
    rw [inner_neg_right, inner_neg_right, real_inner_comm (DX u).2 v.1,
      real_inner_comm u.2 (DX v).1]
    linarith
  exact isSymplecticFDerivAt_kineticEulerStepLp hDGp hDGq hGp_supp hGq_supp h_schwarz τ

/-- Global Fréchet symplecticity of the $i$-th hierarchical kinetic Euler sub-step
`kineticEulerStepLp` directly from $C^2$ regularity of $K_i$. -/
theorem IsHierarchicalKinetic.isSymplecticFDerivAt_kineticEulerStepLp_of_contDiff
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    (hK : IsHierarchicalKinetic K) {i : Fin d}
    (hKd : ContDiff ℝ 2 (K i)) (τ : ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    SeparableSplitting.IsSymplecticFDerivAt
      (kineticEulerStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K) i τ) z :=
  hK.isSymplecticFDerivAt_kineticEulerStepLp_of_contDiffAt hKd.contDiffAt τ

/-- Local Fréchet symplecticity of `potentialKickStepLp` directly from $C^2$ regularity of $V$
at $z.1$. -/
theorem isSymplecticFDerivAt_potentialKickStepLp_of_contDiffAt
    {V : WithLp 2 (Fin d → F) → ℝ}
    {z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)}
    (hV : ContDiffAt ℝ 2 V z.1) (τ : ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt
      (potentialKickStepLp (hierarchicalPotentialGV V) τ) z := by
  let toQ : StrongDual ℝ (WithLp 2 (Fin d → F)) →L[ℝ] WithLp 2 (Fin d → F) :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).symm.toLinearIsometry.toContinuousLinearMap
  let DGV : WithLp 2 (Fin d → F) →L[ℝ] WithLp 2 (Fin d → F) :=
    toQ.comp (fderiv ℝ (fderiv ℝ V) z.1)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ V) z.1 :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgrad_eq : (fun q : WithLp 2 (Fin d → F) ↦
      WithLp.toLp 2 (hierarchicalPotentialGV V q.ofLp)) =
      fun q : WithLp 2 (Fin d → F) ↦ toQ (fderiv ℝ V q) := by
    funext q
    apply (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).injective
    simp [toQ, hierarchicalPotentialGV_apply, toDual_gradient]
  have hDGV : HasFDerivAt
      (fun q : WithLp 2 (Fin d → F) ↦ WithLp.toLp 2 (hierarchicalPotentialGV V q.ofLp))
      DGV z.1 := by
    rw [hgrad_eq]
    exact toQ.hasFDerivAt.comp z.1 hfd_diff.hasFDerivAt
  have h_selfadj : ∀ u v : WithLp 2 (Fin d → F), ⟪DGV u, v⟫_ℝ = ⟪u, DGV v⟫_ℝ := by
    intro u v
    have h1 : ⟪DGV u, v⟫_ℝ = fderiv ℝ (fderiv ℝ V) z.1 u v := by simp [DGV, toQ]
    have h2 : ⟪DGV v, u⟫_ℝ = fderiv ℝ (fderiv ℝ V) z.1 v u := by simp [DGV, toQ]
    rw [h1, real_inner_comm (DGV v) u, h2]
    exact hV.isSymmSndFDerivAt (by simp) u v
  exact isSymplecticFDerivAt_potentialKickStepLp hDGV h_selfadj τ

/-- Global Fréchet symplecticity of `potentialKickStepLp` directly from $C^2$ regularity of $V$. -/
theorem isSymplecticFDerivAt_potentialKickStepLp_of_contDiff
    {V : WithLp 2 (Fin d → F) → ℝ} (hV : ContDiff ℝ 2 V) (τ : ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    SeparableSplitting.IsSymplecticFDerivAt
      (potentialKickStepLp (hierarchicalPotentialGV V) τ) z :=
  isSymplecticFDerivAt_potentialKickStepLp_of_contDiffAt hV.contDiffAt τ

/-- Global Fréchet symplecticity of the $(2d + 1)$-stage hierarchical splitting step
`hierarchicalSplittingStepLp` directly from $C^2$ regularity of $K_i$ and $V$. -/
theorem IsHierarchicalKinetic.isSymplecticFDerivAt_hierarchicalSplittingStepLp_of_contDiff
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ 2 (K i)) (hV : ContDiff ℝ 2 V)
    (h : ℝ) (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    SeparableSplitting.IsSymplecticFDerivAt
      (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
        (hierarchicalPotentialGV V) h) z :=
  isSymplecticFDerivAt_hierarchicalSplittingStepLp
    (fun i τ w ↦ hK.isSymplecticFDerivAt_kineticEulerStepLp_of_contDiff (hKd i) τ w)
    (fun τ w ↦ isSymplecticFDerivAt_potentialKickStepLp_of_contDiff hV τ w) h z

/-- Global Fréchet symplecticity of the fourth-order Yoshida triple-step composition of
`hierarchicalSplittingStepLp` directly from $C^2$ regularity of $K_i$ and $V$. -/
theorem IsHierarchicalKinetic.isSymplecticFDerivAt_yoshidaTripleStep_of_contDiff
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ 2 (K i)) (hV : ContDiff ℝ 2 V)
    (h : ℝ) (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    SeparableSplitting.IsSymplecticFDerivAt
      (yoshidaTripleStep
        (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
          (hierarchicalPotentialGV V)) h) z :=
  isSymplecticFDerivAt_yoshidaTripleStep
    (fun τ w ↦ hK.isSymplecticFDerivAt_hierarchicalSplittingStepLp_of_contDiff hKd hV τ w) h z

end SymplecticFromContDiff

/-! ### 3. Smoothness and Analytic Local Orders 2, 4, and 2(m + 1) -/

section SmoothLocalOrder

private lemma foldl_kineticEulerStepLp_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F)) (τ : ℝ) (l : List (Fin d))
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    l.foldl (fun w i ↦ kineticEulerStepLp Gp Gq i τ w) z =
      (WithLp.toLp 2 (l.foldl (fun w i ↦ kineticEulerStep Gp Gq i τ w) (z.1.ofLp, z.2.ofLp)).1,
        WithLp.toLp 2 (l.foldl (fun w i ↦ kineticEulerStep Gp Gq i τ w)
          (z.1.ofLp, z.2.ofLp)).2) := by
  induction l generalizing z with
  | nil => rfl
  | cons a t ih => exact ih (kineticEulerStepLp Gp Gq a τ z)

private lemma foldr_kineticEulerStepLp_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F)) (τ : ℝ) (l : List (Fin d))
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    l.foldr (fun i w ↦ kineticEulerStepLp Gp Gq i τ w) z =
      (WithLp.toLp 2 (l.foldr (fun i w ↦ kineticEulerStep Gp Gq i τ w) (z.1.ofLp, z.2.ofLp)).1,
        WithLp.toLp 2 (l.foldr (fun i w ↦ kineticEulerStep Gp Gq i τ w)
          (z.1.ofLp, z.2.ofLp)).2) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, ih]; rfl

private lemma hierarchicalSplittingStepLp_eq_fold
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F))
    (GV : (Fin d → F) → (Fin d → F)) (h : ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    hierarchicalSplittingStepLp Gp Gq GV h z =
      (List.finRange d).foldr (fun i w ↦ kineticEulerStepLp Gp Gq i (h / 2) w)
        (potentialKickStepLp GV h
          ((List.finRange d).foldl (fun w i ↦ kineticEulerStepLp Gp Gq i (h / 2) w) z)) := by
  rw [foldl_kineticEulerStepLp_eq, foldr_kineticEulerStepLp_eq]
  rfl

private lemma kineticEulerStepLp_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F)) (i : Fin d) (τ : ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    kineticEulerStepLp Gp Gq i τ z =
      let w := kineticEulerStep Gp Gq i τ (z.1.ofLp, z.2.ofLp)
      (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2) := rfl

private lemma potentialKickStep_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (GV : (Fin d → E) → (Fin d → E)) (τ : ℝ) (z : (Fin d → E) × (Fin d → E)) :
    potentialKickStep GV τ z = (z.1, z.2 - τ • GV z.1) := rfl

private lemma potentialKickStepLp_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}
    (GV : (Fin d → F) → (Fin d → F)) (τ : ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    potentialKickStepLp GV τ z =
      let w := potentialKickStep GV τ (z.1.ofLp, z.2.ofLp)
      (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2) := rfl

private lemma forwardHalfKineticStep_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)) (h : ℝ)
    (z : (Fin d → E) × (Fin d → E)) :
    forwardHalfKineticStep Gp Gq h z =
      (List.finRange d).foldl (fun w i ↦ kineticEulerStep Gp Gq i (h / 2) w) z := rfl

private lemma backwardHalfKineticStep_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → E) → (Fin d → E) → (Fin d → E)) (h : ℝ)
    (z : (Fin d → E) × (Fin d → E)) :
    backwardHalfKineticStep Gp Gq h z =
      (List.finRange d).foldr (fun i w ↦ kineticEulerStep Gp Gq i (h / 2) w) z := rfl

private lemma hierarchicalSplittingStepLp_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F))
    (GV : (Fin d → F) → (Fin d → F)) (h : ℝ)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    hierarchicalSplittingStepLp Gp Gq GV h z =
      let w := hierarchicalSplittingStep Gp Gq GV h (z.1.ofLp, z.2.ofLp)
      (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2) := rfl

/-- Zero-step identity for `hierarchicalSplittingStepLp`. -/
@[simp, grind =] theorem hierarchicalSplittingStepLp_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d : ℕ}
    (Gp Gq : Fin d → (Fin d → F) → (Fin d → F) → (Fin d → F))
    (GV : (Fin d → F) → (Fin d → F))
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    hierarchicalSplittingStepLp Gp Gq GV 0 z = z := by
  have hfl : ∀ (l : List (Fin d)) (w : (Fin d → F) × (Fin d → F)),
      l.foldl (fun acc i ↦ kineticEulerStep Gp Gq i (0 / 2) acc) w = w := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons a t ih =>
      intro w
      rw [List.foldl_cons, show kineticEulerStep Gp Gq a (0 / 2) w = w by simp [zero_div], ih]
  have hfr : ∀ (l : List (Fin d)) (w : (Fin d → F) × (Fin d → F)),
      l.foldr (fun i acc ↦ kineticEulerStep Gp Gq i (0 / 2) acc) w = w := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons a t ih => intro w; rw [List.foldr_cons, ih]; simp [zero_div]
  rw [hierarchicalSplittingStepLp_eq, hierarchicalSplittingStep_def, forwardHalfKineticStep_eq,
    backwardHalfKineticStep_eq, hfl, potentialKickStep_zero_apply, hfr]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {d : ℕ}

private lemma contDiff_kineticEulerStepLp
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {i : Fin d} {n : WithTop ℕ∞} (hKd : ContDiff ℝ (n + 1) (K i)) :
    ContDiff ℝ n
      (Function.uncurry
        (kineticEulerStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K) i)) := by
  have hdiff : ∀ w, DifferentiableAt ℝ (K i) w := fun w ↦
    hKd.contDiffAt.differentiableAt (by simp)
  have hfun : Function.uncurry
      (kineticEulerStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K) i) =
      fun p : ℝ × (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) ↦
        p.2 + p.1 • stdHamVec (K i) p.2 := by
    funext ⟨τ, w⟩
    have hX := partialGradients_eq_stdHamVec (hdiff w)
    ext k
    · simp [kineticEulerStepLp_eq, kineticEulerStep_fst, hierarchicalKineticGp_apply, ← hX]
    · simp [kineticEulerStepLp_eq, kineticEulerStep_snd, hierarchicalKineticGq_apply, ← hX,
        sub_eq_add_neg]
  rw [hfun]
  exact contDiff_snd.add (contDiff_fst.smul ((contDiff_stdHamVec hKd).comp contDiff_snd))

private lemma contDiff_potentialKickStepLp
    {V : WithLp 2 (Fin d → F) → ℝ} {n : WithTop ℕ∞} (hV : ContDiff ℝ (n + 1) V) :
    ContDiff ℝ n (Function.uncurry (potentialKickStepLp (hierarchicalPotentialGV V))) := by
  let toQ : StrongDual ℝ (WithLp 2 (Fin d → F)) →L[ℝ] WithLp 2 (Fin d → F) :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_cd : ContDiff ℝ n (gradient V) := by
    have hfun : gradient V = fun q : WithLp 2 (Fin d → F) ↦ toQ (fderiv ℝ V q) := by
      funext q
      apply (InnerProductSpace.toDual ℝ (WithLp 2 (Fin d → F))).injective
      simp [toQ, toDual_gradient]
    rw [hfun]
    exact toQ.contDiff.comp (hV.fderiv_right le_rfl)
  have hfun : Function.uncurry (potentialKickStepLp (hierarchicalPotentialGV V)) =
      fun p : ℝ × (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) ↦
        (p.2.1, p.2.2 - p.1 • gradient V p.2.1) := by
    funext ⟨τ, w⟩
    ext k
    · rfl
    · simp [potentialKickStepLp_eq, potentialKickStep_eq, hierarchicalPotentialGV_apply]
  rw [hfun]
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).sub
      (contDiff_fst.smul (hgrad_cd.comp (contDiff_fst.comp contDiff_snd))))

/-- Joint $C^\infty$ smoothness of `hierarchicalSplittingStepLp` in `(h, z)` whenever every kinetic
summand $K_i$ and the potential $V$ are $C^\infty$. -/
theorem contDiff_hierarchicalSplittingStepLp
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞
      (Function.uncurry
        (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
          (hierarchicalPotentialGV V))) := by
  let Gp := hierarchicalKineticGp K
  let Gq := hierarchicalKineticGq K
  let GV := hierarchicalPotentialGV V
  have hkin : ∀ i : Fin d, ContDiff ℝ ∞ (Function.uncurry (kineticEulerStepLp Gp Gq i)) :=
    fun i ↦ contDiff_kineticEulerStepLp (by simpa using hKd i)
  have hpot : ContDiff ℝ ∞ (Function.uncurry (potentialKickStepLp GV)) :=
    contDiff_potentialKickStepLp (by simpa using hV)
  have hfoldl : ∀ l : List (Fin d), ContDiff ℝ ∞
      (fun p : ℝ × (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) ↦
        l.foldl (fun w i ↦ kineticEulerStepLp Gp Gq i (p.1 / 2) w) p.2) := by
    intro l
    induction l with
    | nil => exact contDiff_snd
    | cons a t ih =>
      exact ih.comp (contDiff_fst.prodMk
        ((hkin a).comp ((contDiff_fst.div_const 2).prodMk contDiff_snd)))
  have hfoldr : ∀ l : List (Fin d), ContDiff ℝ ∞
      (fun p : ℝ × (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) ↦
        l.foldr (fun i w ↦ kineticEulerStepLp Gp Gq i (p.1 / 2) w) p.2) := by
    intro l
    induction l with
    | nil => exact contDiff_snd
    | cons a t ih => exact (hkin a).comp ((contDiff_fst.div_const 2).prodMk ih)
  have hfun : Function.uncurry (hierarchicalSplittingStepLp Gp Gq GV) =
      (fun p : ℝ × (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) ↦
        (List.finRange d).foldr (fun i w ↦ kineticEulerStepLp Gp Gq i (p.1 / 2) w) p.2) ∘
      (fun p : ℝ × (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) ↦
        (p.1, potentialKickStepLp GV p.1
          ((List.finRange d).foldl (fun w i ↦ kineticEulerStepLp Gp Gq i (p.1 / 2) w) p.2))) :=
    funext fun ⟨h, z⟩ ↦ hierarchicalSplittingStepLp_eq_fold Gp Gq GV h z
  rw [hfun]
  exact (hfoldr (List.finRange d)).comp
    (contDiff_fst.prodMk (hpot.comp (contDiff_fst.prodMk (hfoldl (List.finRange d)))))

/-- Exact time-symmetry $\Phi^{\mathrm{hier}}_{-h} \circ \Phi^{\mathrm{hier}}_h = \mathrm{id}$
on the Hilbert block phase space for every strictly hierarchical kinetic family $K$. -/
theorem IsHierarchicalKinetic.hierarchicalSplittingStepLp_neg_comp
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    (hK : IsHierarchicalKinetic K) (V : WithLp 2 (Fin d → F) → ℝ)
    (h : ℝ) (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
      (hierarchicalPotentialGV V) (-h)
      (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
        (hierarchicalPotentialGV V) h z) = z := by
  rw [hierarchicalSplittingStepLp_eq, hierarchicalSplittingStepLp_eq]
  dsimp only
  rw [hK.isHierarchicalGradient.hierarchicalSplittingStep_neg_comp (hierarchicalPotentialGV V) h]

private lemma hasDerivAt_comp_step_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ₁ Φ₂ : ℝ → E → E} {z v₁ v₂ : E}
    (hΦ₁_diff : DifferentiableAt ℝ (Function.uncurry Φ₁) (0, z))
    (hΦ₁_zero : ∀ w : E, Φ₁ 0 w = w)
    (hΦ₂_zero : Φ₂ 0 z = z)
    (hv₁ : HasDerivAt (fun h ↦ Φ₁ h z) v₁ 0)
    (hv₂ : HasDerivAt (fun h ↦ Φ₂ h z) v₂ 0) :
    HasDerivAt (fun h ↦ Φ₁ h (Φ₂ h z)) (v₁ + v₂) 0 := by
  let D := fderiv ℝ (Function.uncurry Φ₁) (0, z)
  have hD : HasFDerivAt (Function.uncurry Φ₁) D (0, z) := hΦ₁_diff.hasFDerivAt
  have hD1 : D (1, 0) = v₁ := by
    have hcomp : HasDerivAt (Function.uncurry Φ₁ ∘ fun x : ℝ ↦ (x, z)) (D (1, 0)) 0 :=
      hD.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
    exact hcomp.unique hv₁
  have hD2 : D (0, v₂) = v₂ := by
    have hcomp : HasFDerivAt (fun w : E ↦ Function.uncurry Φ₁ (0, w))
        (D.comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
      hD.comp z ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
    have hid : HasFDerivAt (fun w : E ↦ Function.uncurry Φ₁ (0, w))
        (ContinuousLinearMap.id ℝ E) z := by
      have hfun : (fun w : E ↦ Function.uncurry Φ₁ (0, w)) = id := funext hΦ₁_zero
      rw [hfun]; exact hasFDerivAt_id z
    exact congrFun (congrArg DFunLike.coe (hcomp.unique hid)) v₂
  have hD' : HasFDerivAt (Function.uncurry Φ₁) D (0, Φ₂ 0 z) := by simpa [hΦ₂_zero] using hD
  have hmain : HasDerivAt (Function.uncurry Φ₁ ∘ fun x : ℝ ↦ (x, Φ₂ x z)) (D (1, v₂)) 0 :=
    hD'.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk hv₂)
  have hsplit : D (1, v₂) = v₁ + v₂ := by
    have hvec : ((1 : ℝ), v₂) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), v₂) := by ext <;> simp
    rw [hvec, map_add, hD1, hD2]
  rw [hsplit] at hmain
  exact hmain

/-- Exact step-size derivative at $h = 0$ of `hierarchicalSplittingStepLp`:
$\left.\frac{d}{dh}\right|_{h = 0} \Phi^{\mathrm{hier}}_h(z) = X_H(z)$. -/
theorem hasDerivAt_hierarchicalSplittingStepLp_zero
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hKd : ∀ i : Fin d, ContDiff ℝ 2 (K i)) (hV : ContDiff ℝ 2 V)
    (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :
    HasDerivAt
      (fun h ↦ hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
        (hierarchicalPotentialGV V) h z)
      (hierarchicalHamVec K V z) 0 := by
  let Gp := hierarchicalKineticGp K
  let Gq := hierarchicalKineticGq K
  let GV := hierarchicalPotentialGV V
  let kinVec : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) →
      (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) := fun i w ↦
    (WithLp.toLp 2 (Gp i w.1.ofLp w.2.ofLp), -WithLp.toLp 2 (Gq i w.1.ofLp w.2.ofLp))
  have hkin_step_deriv : ∀ (i : Fin d) (w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)),
      HasDerivAt (fun h : ℝ ↦ kineticEulerStepLp Gp Gq i (h / 2) w)
        ((1 / 2 : ℝ) • kinVec i w) 0 := by
    intro i w
    have hd : HasDerivAt (fun h : ℝ ↦ h / 2) (1 / 2 : ℝ) 0 :=
      (hasDerivAt_id (0 : ℝ)).div_const 2
    have h1 := (hd.smul_const (WithLp.toLp 2 (Gp i w.1.ofLp w.2.ofLp))).const_add w.1
    have h2 : HasDerivAt (fun h : ℝ ↦ w.2 - (h / 2) • WithLp.toLp 2 (Gq i w.1.ofLp w.2.ofLp))
        ((1 / 2 : ℝ) • (-WithLp.toLp 2 (Gq i w.1.ofLp w.2.ofLp))) 0 := by
      rw [smul_neg]
      exact (hd.smul_const (WithLp.toLp 2 (Gq i w.1.ofLp w.2.ofLp))).const_sub w.2
    exact h1.prodMk h2
  have hpot_deriv : ∀ w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F),
      HasDerivAt (fun h : ℝ ↦ potentialKickStepLp GV h w)
        (0, -WithLp.toLp 2 (GV w.1.ofLp)) 0 := fun w ↦
    (hasDerivAt_const (0 : ℝ) w.1).prodMk (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 (GV w.1.ofLp))).const_sub w.2)
  have htwo : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
  have hkin_cd : ∀ i : Fin d, ContDiff ℝ 1 (Function.uncurry (kineticEulerStepLp Gp Gq i)) :=
    fun i ↦ contDiff_kineticEulerStepLp (n := 1) (htwo.symm ▸ hKd i)
  have hpot_cd : ContDiff ℝ 1 (Function.uncurry (potentialKickStepLp GV)) :=
    contDiff_potentialKickStepLp (n := 1) (htwo.symm ▸ hV)
  have hfoldl : ∀ l : List (Fin d),
      let Φl : ℝ → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) →
          (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :=
        fun h w ↦ l.foldl (fun acc i ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) w
      ContDiff ℝ 1 (Function.uncurry Φl) ∧ (∀ w, Φl 0 w = w) ∧
        ∀ w, HasDerivAt (fun h ↦ Φl h w) ((1 / 2 : ℝ) • (l.map (fun i ↦ kinVec i w)).sum) 0 := by
    intro l
    induction l with
    | nil =>
      exact ⟨contDiff_snd, fun _ ↦ rfl, fun w ↦ by simpa using hasDerivAt_const (0 : ℝ) w⟩
    | cons a t ih =>
      obtain ⟨ht_cd, ht_zero, ht_deriv⟩ := ih
      have hstep0 : ∀ w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F),
          kineticEulerStepLp Gp Gq a (0 / 2) w = w := fun w ↦ by
        rw [kineticEulerStepLp_eq, zero_div, kineticEulerStep_zero_apply]
      refine ⟨ht_cd.comp (contDiff_fst.prodMk
          ((hkin_cd a).comp ((contDiff_fst.div_const 2).prodMk contDiff_snd))),
        fun w ↦ by simp only [List.foldl_cons, hstep0, ht_zero], fun w ↦ ?_⟩
      have hcomp := hasDerivAt_comp_step_zero
        (ht_cd.differentiable (by norm_num) (0, w)) ht_zero (hstep0 w)
        (ht_deriv w) (hkin_step_deriv a w)
      have hsum : (1 / 2 : ℝ) • (t.map (fun i ↦ kinVec i w)).sum + (1 / 2 : ℝ) • kinVec a w =
          (1 / 2 : ℝ) • ((a :: t).map (fun i ↦ kinVec i w)).sum := by
        simp only [List.map_cons, List.sum_cons, smul_add, add_comm]
      rw [← hsum]
      exact hcomp
  have hfoldr : ∀ l : List (Fin d),
      let Φr : ℝ → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) →
          (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) :=
        fun h w ↦ l.foldr (fun i acc ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) w
      ContDiff ℝ 1 (Function.uncurry Φr) ∧ (∀ w, Φr 0 w = w) ∧
        ∀ w, HasDerivAt (fun h ↦ Φr h w) ((1 / 2 : ℝ) • (l.map (fun i ↦ kinVec i w)).sum) 0 := by
    intro l
    induction l with
    | nil =>
      exact ⟨contDiff_snd, fun _ ↦ rfl, fun w ↦ by simpa using hasDerivAt_const (0 : ℝ) w⟩
    | cons a t ih =>
      obtain ⟨ht_cd, ht_zero, ht_deriv⟩ := ih
      have hstep0 : ∀ w : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F),
          kineticEulerStepLp Gp Gq a (0 / 2) w = w := fun w ↦ by
        rw [kineticEulerStepLp_eq, zero_div, kineticEulerStep_zero_apply]
      refine ⟨(hkin_cd a).comp ((contDiff_fst.div_const 2).prodMk ht_cd),
        fun w ↦ by simp only [List.foldr_cons, ht_zero, hstep0], fun w ↦ ?_⟩
      have hstep_cd : ContDiff ℝ 1 (Function.uncurry fun h
          (u : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) ↦
          kineticEulerStepLp Gp Gq a (h / 2) u) :=
        (hkin_cd a).comp ((contDiff_fst.div_const 2).prodMk contDiff_snd)
      have hcomp := hasDerivAt_comp_step_zero
        (Φ₁ := fun h u ↦ kineticEulerStepLp Gp Gq a (h / 2) u)
        (Φ₂ := fun h u ↦ t.foldr (fun i acc ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) u)
        (hstep_cd.differentiable (by norm_num) (0, w)) hstep0 (ht_zero w)
        (hkin_step_deriv a w) (ht_deriv w)
      have hsum : (1 / 2 : ℝ) • kinVec a w + (1 / 2 : ℝ) • (t.map (fun i ↦ kinVec i w)).sum =
          (1 / 2 : ℝ) • ((a :: t).map (fun i ↦ kinVec i w)).sum := by
        simp only [List.map_cons, List.sum_cons, smul_add]
      rw [← hsum]
      exact hcomp
  obtain ⟨_, hfl_zero, hfl_deriv⟩ := hfoldl (List.finRange d)
  obtain ⟨hfr_cd, hfr_zero, hfr_deriv⟩ := hfoldr (List.finRange d)
  have hmid_zero : potentialKickStepLp GV 0
      ((List.finRange d).foldl (fun acc i ↦ kineticEulerStepLp Gp Gq i (0 / 2) acc) z) = z := by
    change potentialKickStepLp GV 0
      ((fun h w ↦ (List.finRange d).foldl (fun acc i ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) w)
        0 z) = z
    rw [hfl_zero z, potentialKickStepLp_eq, potentialKickStep_zero_apply]
  have hmid_deriv := hasDerivAt_comp_step_zero
    (Φ₁ := potentialKickStepLp GV)
    (Φ₂ := fun h u ↦ (List.finRange d).foldl (fun acc i ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) u)
    (hpot_cd.differentiable (by norm_num) (0, z))
    (fun w ↦ by rw [potentialKickStepLp_eq, potentialKickStep_zero_apply])
    (hfl_zero z) (hpot_deriv z) (hfl_deriv z)
  have hfull := hasDerivAt_comp_step_zero
    (Φ₁ := fun h u ↦ (List.finRange d).foldr (fun i acc ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) u)
    (Φ₂ := fun h u ↦ potentialKickStepLp GV h
      ((List.finRange d).foldl (fun acc i ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) u))
    (hfr_cd.differentiable (by norm_num) (0, z)) hfr_zero hmid_zero (hfr_deriv z) hmid_deriv
  have hfun : (fun h ↦ hierarchicalSplittingStepLp Gp Gq GV h z) =
      fun h ↦ (List.finRange d).foldr (fun i acc ↦ kineticEulerStepLp Gp Gq i (h / 2) acc)
        (potentialKickStepLp GV h
          ((List.finRange d).foldl (fun acc i ↦ kineticEulerStepLp Gp Gq i (h / 2) acc) z)) :=
    funext fun h ↦ hierarchicalSplittingStepLp_eq_fold Gp Gq GV h z
  have hv_eq :
      (1 / 2 : ℝ) • ((List.finRange d).map (fun i ↦ kinVec i z)).sum +
        ((0, -WithLp.toLp 2 (GV z.1.ofLp)) +
          (1 / 2 : ℝ) • ((List.finRange d).map (fun i ↦ kinVec i z)).sum) =
        hierarchicalHamVec K V z := by
    rw [← Fin.sum_univ_def]
    have hhalf : (1 / 2 : ℝ) • (∑ i : Fin d, kinVec i z) +
        ((0, -WithLp.toLp 2 (GV z.1.ofLp)) + (1 / 2 : ℝ) • (∑ i : Fin d, kinVec i z)) =
        (∑ i : Fin d, kinVec i z) + (0, -WithLp.toLp 2 (GV z.1.ofLp)) := by
      calc (1 / 2 : ℝ) • (∑ i : Fin d, kinVec i z) +
            ((0, -WithLp.toLp 2 (GV z.1.ofLp)) + (1 / 2 : ℝ) • (∑ i : Fin d, kinVec i z))
          = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • (∑ i : Fin d, kinVec i z) +
              (0, -WithLp.toLp 2 (GV z.1.ofLp)) := by
            rw [add_smul]; abel
        _ = (∑ i : Fin d, kinVec i z) + (0, -WithLp.toLp 2 (GV z.1.ofLp)) := by
            norm_num
    rw [hhalf]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, add_zero, hierarchicalHamVec_fst, kinVec, toLp_sum_eq]
      rfl
    · simp only [Prod.snd_add, Prod.snd_sum, hierarchicalHamVec_snd, kinVec,
        Finset.sum_neg_distrib]
      ext k
      simp [PiLp.add_apply, PiLp.neg_apply, Gq, GV, hierarchicalKineticGq_apply,
        hierarchicalPotentialGV_apply]
      abel
  rw [hfun, ← hv_eq]
  exact hfull

/-- Any jointly $C^\infty$ one-step integrator $\Phi$ with $\Phi_0(z) = z$ and
$\left.\frac{d}{dh}\right|_{h = 0} \Phi_h(z) = f(z)$ has global smooth local order $1$ for $f$. -/
theorem hasSmoothLocalOrderFor_one_of_hasDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Φ : ℝ → E → E}
    (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ))
    (hΦ_zero : ∀ z : E, Φ 0 z = z)
    (hΦ_deriv : ∀ z : E, HasDerivAt (fun h ↦ Φ h z) (f z) 0) :
    SymmetricComposition.HasSmoothLocalOrderFor f 1 Φ := by
  intro y₀ y ⟨u, hu_nhds, hy_cd⟩ hy0 hy_ode
  let g : ℝ → E := fun h ↦ Φ h y₀ - y h
  have hΦ_y₀ : ContDiff ℝ ∞ (fun h : ℝ ↦ Φ h y₀) :=
    hΦ_cd.comp (contDiff_id.prodMk contDiff_const)
  have hg_cd : ContDiffAt ℝ 2 g 0 :=
    (hΦ_y₀.of_le (by simp)).contDiffAt.sub ((hy_cd.contDiffAt hu_nhds).of_le (by simp))
  have hg0 : g 0 = 0 := by simp [g, hΦ_zero, hy0]
  have hy_d0 : HasDerivAt y (f y₀) 0 := by
    have hy_diff : DifferentiableAt ℝ y 0 :=
      ((hy_cd.contDiffAt hu_nhds).of_le (m := 1) (by simp)).differentiableAt (by norm_num)
    simpa [show deriv y 0 = f y₀ by simpa [hy0] using hy_ode.self_of_nhds] using hy_diff.hasDerivAt
  have hgd0 : deriv g 0 = 0 := by
    have hd := (hΦ_deriv y₀).sub hy_d0
    have hfun : (fun h ↦ Φ h y₀) - y = g := rfl
    rw [hfun, sub_self] at hd
    exact hd.deriv
  have hg_ev_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t :=
    (hg_cd.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)
  have hderiv_diff : DifferentiableAt ℝ (deriv g) 0 := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
      (hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp_diff : DifferentiableAt ℝ (fun t : ℝ ↦ fderiv ℝ g t 1) 0 :=
      (ContinuousLinearMap.apply ℝ E (1 : ℝ)).differentiableAt.comp 0 hfd_diff
    have hev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ fderiv ℝ g t 1 :=
      hg_ev_diff.mono fun t ht ↦ ht.hasFDerivAt.hasDerivAt.deriv
    exact hcomp_diff.congr_of_eventuallyEq hev
  have hderiv_bigO : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun t ↦ deriv g t) (fun t ↦ t) := by
    simpa [hgd0] using hderiv_diff.hasDerivAt.isBigO_sub
  obtain ⟨C, hC_ev⟩ := hderiv_bigO.bound
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hboth : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t ∧ ‖deriv g t‖ ≤ C' * ‖t‖ := by
    filter_upwards [hg_ev_diff, hC_ev] with t ht1 ht2
    exact ⟨ht1, le_trans ht2 (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg t))⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hboth
  rw [Asymptotics.isBigO_iff]
  refine ⟨C', ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
  have hh_lt : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
  have habs_uIcc : ∀ t ∈ Set.uIcc (0 : ℝ) h, |t| ≤ |h| := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [abs_le] <;> constructor <;> linarith [neg_abs_le h, le_abs_self h]
  have hseg : Set.uIcc 0 h ⊆ Metric.ball (0 : ℝ) δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (habs_uIcc t ht) hh_lt
  have hbound : ∀ t ∈ Set.uIcc 0 h, ‖deriv g t‖ ≤ C' * |h| := fun t ht ↦ by
    have ht_b := (hδ (by simpa [Metric.mem_ball] using hseg ht)).2
    simpa [Real.norm_eq_abs] using
      le_trans ht_b (mul_le_mul_of_nonneg_left (habs_uIcc t ht) hC'_nonneg)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
    (fun t ht ↦ (hδ (by simpa [Metric.mem_ball] using hseg ht)).1)
    hbound (convex_uIcc 0 h) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
  simpa [Real.norm_eq_abs, norm_pow, sq, mul_assoc] using hmvt

/-- First-order smooth local accuracy of `hierarchicalSplittingStepLp` for `hierarchicalHamVec K V`
whenever every $K_i$ and $V$ are $C^\infty$. -/
theorem hasSmoothLocalOrderFor_one_hierarchicalSplittingStepLp
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) :
    SymmetricComposition.HasSmoothLocalOrderFor (hierarchicalHamVec K V) 1
      (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
        (hierarchicalPotentialGV V)) :=
  hasSmoothLocalOrderFor_one_of_hasDerivAt_zero
    (contDiff_hierarchicalSplittingStepLp hKd hV)
    (hierarchicalSplittingStepLp_zero _ _ _)
    (hasDerivAt_hierarchicalSplittingStepLp_zero
      (fun i ↦ (hKd i).of_le (by simp)) (hV.of_le (by simp)))

/-- Second-order smooth local accuracy of `hierarchicalSplittingStepLp` for `hierarchicalHamVec K V`
obtained from strict hierarchy (time-symmetry) and $C^\infty$ regularity via the even-order boost
for time-symmetric integrators. -/
theorem IsHierarchicalKinetic.hasSmoothLocalOrderFor_two_hierarchicalSplittingStepLp
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) :
    SymmetricComposition.HasSmoothLocalOrderFor (hierarchicalHamVec K V) 2
      (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
        (hierarchicalPotentialGV V)) := by
  simpa using
    (hasSmoothLocalOrderFor_one_hierarchicalSplittingStepLp hKd hV).even_order_of_symmetric
      (n := 0) (contDiff_hierarchicalSplittingStepLp hKd hV)
      (hierarchicalSplittingStepLp_zero _ _ _) (hK.hierarchicalSplittingStepLp_neg_comp V)

private lemma yoshidaTripleWeights_eq (n : ℕ) :
    SymmetricComposition.yoshidaTripleWeights n =
      let α : ℝ := (2 - Real.rpow 2 ((1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)))⁻¹
      [α, 1 - 2 * α, α] := rfl

/-- Exact identification of `HierarchicalSplitting.yoshidaTripleStep` with
`SymmetricComposition.composeStep _ (SymmetricComposition.yoshidaTripleWeights 1)`. -/
theorem yoshidaTripleStep_eq_composeStep {X : Type*} (Φ : ℝ → X → X) (h : ℝ) (z : X) :
    yoshidaTripleStep Φ h z =
      SymmetricComposition.composeStep Φ (SymmetricComposition.yoshidaTripleWeights 1) h z := by
  have hα : yoshidaAlpha = (2 - Real.rpow 2 ((1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [yoshidaAlpha_def, one_div]; norm_num
  have hβ : yoshidaBeta = 1 - 2 * yoshidaAlpha := by linarith [yoshida_sum_eq_one]
  simp only [yoshidaTripleStep_apply, yoshidaTripleWeights_eq,
    SymmetricComposition.composeStep_cons, SymmetricComposition.composeStep_nil, ← hα, ← hβ]

/-- Fourth-order smooth local accuracy of `yoshidaTripleStep (hierarchicalSplittingStepLp ...)`
for `hierarchicalHamVec K V` under strict hierarchy and $C^\infty$ regularity. -/
theorem IsHierarchicalKinetic.hasSmoothLocalOrderFor_four_yoshidaTripleStep
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) :
    SymmetricComposition.HasSmoothLocalOrderFor (hierarchicalHamVec K V) 4
      (yoshidaTripleStep
        (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
          (hierarchicalPotentialGV V))) := by
  have heq : yoshidaTripleStep
      (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
        (hierarchicalPotentialGV V)) =
      SymmetricComposition.composeStep
        (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
          (hierarchicalPotentialGV V))
        (SymmetricComposition.yoshidaTripleWeights 1) :=
    funext fun h ↦ funext fun z ↦ yoshidaTripleStep_eq_composeStep _ h z
  rw [heq]
  exact
    (hK.hasSmoothLocalOrderFor_two_hierarchicalSplittingStepLp hKd hV).composeStep_of_yoshidaSuzuki
      (n := 1) le_rfl (contDiff_hierarchicalSplittingStepLp hKd hV)
      (hierarchicalSplittingStepLp_zero _ _ _) (hK.hierarchicalSplittingStepLp_neg_comp V)
      (SymmetricComposition.isYoshidaSuzukiWeights_yoshidaTripleWeights le_rfl)

/-- Arbitrary even-order $2(m + 1)$ smooth local accuracy of $m$-fold iterated Yoshida composition
applied to `hierarchicalSplittingStepLp` under strict hierarchy and $C^\infty$ regularity. -/
theorem IsHierarchicalKinetic.hasSmoothLocalOrderFor_iteratedYoshida
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) (m : ℕ) :
    SymmetricComposition.HasSmoothLocalOrderFor (hierarchicalHamVec K V) (2 * (m + 1))
      (SymmetricComposition.composeStep
        (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
          (hierarchicalPotentialGV V))
        (SymmetricComposition.iteratedYoshidaWeights m)) := by
  have h2 := hK.hasSmoothLocalOrderFor_two_hierarchicalSplittingStepLp hKd hV
  exact (h2.composeStep_iteratedYoshidaWeights
    (contDiff_hierarchicalSplittingStepLp hKd hV) (hierarchicalSplittingStepLp_zero _ _ _)
    (hK.hierarchicalSplittingStepLp_neg_comp V) m).2.2.2

end SmoothLocalOrder

/-! ### 4. General Hilbert-Space Implicit Midpoint Symplecticity -/

section ImplicitMidpoint

/-- Identification of `TauCeti.stdSymplecticForm` with `SeparableSplitting.pairingSymplecticForm`
on any real inner product phase space `E × E`. -/
theorem stdSymplecticForm_eq_pairingSymplecticForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E × E) :
    TauCeti.stdSymplecticForm u v = SeparableSplitting.pairingSymplecticForm u v := by
  rw [TauCeti.stdSymplecticForm_apply, SeparableSplitting.pairingSymplecticForm_apply,
    real_inner_comm u.2 v.1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Algebraic Hilbert-space implicit midpoint symplecticity: if a bounded linear operator
`DΦ : (E × E) →L[ℝ] (E × E)` satisfies the differentiated implicit midpoint relation
`DΦ u - u = (τ / 2) • fderiv ℝ (stdHamVec H) m (u + DΦ u)` for a $C^2$ Hamiltonian $H$ at $m$,
then `DΦ` is symplectic (with no finite-dimensionality or invertibility hypothesis). -/
theorem isSymplecticLinear_of_implicitMidpoint_fderiv
    {H : E × E → ℝ} {m : E × E} (hH : ContDiffAt ℝ 2 H m)
    {τ : ℝ} {DΦ : (E × E) →L[ℝ] (E × E)}
    (hrel : ∀ u : E × E,
      DΦ u - u = (τ / 2) • fderiv ℝ (stdHamVec H) m (u + DΦ u)) :
    SeparableSplitting.IsSymplecticLinear DΦ := by
  rw [SeparableSplitting.isSymplecticLinear_iff]
  intro u v
  rw [← stdSymplecticForm_eq_pairingSymplecticForm, ← stdSymplecticForm_eq_pairingSymplecticForm]
  have hbilin :
      TauCeti.stdSymplecticForm (DΦ u - u) (DΦ v + v) +
        TauCeti.stdSymplecticForm (DΦ u + u) (DΦ v - v) =
        2 * (TauCeti.stdSymplecticForm (DΦ u) (DΦ v) - TauCeti.stdSymplecticForm u v) := by
    simp only [TauCeti.stdSymplecticForm_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, inner_sub_left, inner_add_left, inner_add_right, inner_sub_right]
    ring
  have hvanish :
      TauCeti.stdSymplecticForm (DΦ u - u) (DΦ v + v) +
        TauCeti.stdSymplecticForm (DΦ u + u) (DΦ v - v) = 0 := by
    rw [hrel u, hrel v, add_comm (DΦ v) v, add_comm (DΦ u) u]
    have hinf := apply_fderiv_stdHamVec_add hH (u + DΦ u) (v + DΦ v)
    simp only [TauCeti.stdSymplecticForm_apply, Prod.smul_fst, Prod.smul_snd,
      real_inner_smul_left, real_inner_smul_right] at hinf ⊢
    linear_combination (τ / 2) * hinf
  linarith

/-- Fréchet symplecticity of the implicit midpoint method on any real Hilbert phase space `E × E`
for an arbitrary $C^2$ Hamiltonian $H$: any locally differentiable map $\Phi$ satisfying
$\Phi(w) - w = \tau X_H\bigl(\tfrac{1}{2}(w + \Phi(w))\bigr)$ near $z$ with $H$ of class $C^2$
at the midpoint $\tfrac{1}{2}(z + \Phi(z))$ is Fréchet symplectic at $z$. -/
theorem isSymplecticFDerivAt_implicitMidpoint_of_contDiffAt
    {H : E × E → ℝ} {Φ : E × E → E × E} {τ : ℝ} {z : E × E}
    (hΦ : DifferentiableAt ℝ Φ z)
    (hH : ContDiffAt ℝ 2 H ((1 / 2 : ℝ) • (z + Φ z)))
    (hmid : ∀ᶠ w in 𝓝 z,
      Φ w - w = τ • stdHamVec H ((1 / 2 : ℝ) • (w + Φ w))) :
    SeparableSplitting.IsSymplecticFDerivAt Φ z := by
  let DΦ := fderiv ℝ Φ z
  let m : E × E := (1 / 2 : ℝ) • (z + Φ z)
  let X := stdHamVec H
  have hX_diff : DifferentiableAt ℝ X m :=
    (hasFDerivAt_stdHamVec_of_contDiffAt hH).differentiableAt
  have hmid_fd : HasFDerivAt (fun w : E × E ↦ (1 / 2 : ℝ) • (w + Φ w))
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (E × E) + DΦ)) z :=
    ((hasFDerivAt_id z).add hΦ.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hlhs : HasFDerivAt (fun w : E × E ↦ Φ w - w)
      (DΦ - ContinuousLinearMap.id ℝ (E × E)) z :=
    hΦ.hasFDerivAt.sub (hasFDerivAt_id z)
  have hrhs : HasFDerivAt
      (fun w : E × E ↦ τ • X ((1 / 2 : ℝ) • (w + Φ w)))
      (τ • (fderiv ℝ X m).comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (E × E) + DΦ))) z :=
    (hX_diff.hasFDerivAt.comp z hmid_fd).const_smul τ
  have hEq := (hlhs.congr_of_eventuallyEq (hmid.mono fun _ hw ↦ hw.symm)).unique hrhs
  refine ⟨DΦ, hΦ.hasFDerivAt, isSymplecticLinear_of_implicitMidpoint_fderiv hH (τ := τ) fun u ↦ ?_⟩
  have hu := congrFun (congrArg DFunLike.coe hEq) u
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.comp_apply, add_apply, map_smul, smul_smul] at hu
  simpa [m, X, div_eq_mul_inv, map_add, smul_add] using hu

/-- Finite-dimensional specialization of `isSymplecticFDerivAt_implicitMidpoint_of_contDiffAt`
stated directly in terms of `TauCeti.stdSymplecticForm.hamiltonianVectorField`. -/
theorem isSymplecticFDerivAt_implicitMidpoint_hamiltonianVectorField [FiniteDimensional ℝ E]
    {H : E × E → ℝ} {Φ : E × E → E × E} {τ : ℝ} {z : E × E}
    (hΦ : DifferentiableAt ℝ Φ z)
    (hH : ContDiffAt ℝ 2 H ((1 / 2 : ℝ) • (z + Φ z)))
    (hmid : ∀ᶠ w in 𝓝 z,
      Φ w - w = τ • TauCeti.stdSymplecticForm.hamiltonianVectorField H
        ((1 / 2 : ℝ) • (w + Φ w))) :
    SeparableSplitting.IsSymplecticFDerivAt Φ z := by
  refine isSymplecticFDerivAt_implicitMidpoint_of_contDiffAt (τ := τ) hΦ hH ?_
  filter_upwards [hmid] with w hw
  rwa [stdHamVec_eq_hamiltonianVectorField]

end ImplicitMidpoint

/-! ### 5. Non-Degenerate Curved Hierarchical Hamiltonian Witness -/

section HamiltonianWitness

/-- Non-degenerate curved $2$-level hierarchical Hamiltonian witness on
`(WithLp 2 (Fin 2 → ℝ)) × (WithLp 2 (Fin 2 → ℝ))`:
$K_0(q, p) = \frac{1}{2} p_0^2$, $K_1(q, p) = \frac{1}{2}(1 + q_0^2) p_1^2$,
$V(q) = \frac{1}{2}(q_0^2 + q_1^2)$. Verifies `IsHierarchicalKinetic`, $C^\infty$ regularity,
everywhere Fréchet symplecticity, second-order local accuracy of `hierarchicalSplittingStepLp`,
and fourth-order local accuracy of `yoshidaTripleStep`. -/
theorem hierarchicalHamiltonian_twoLevel_witness :
    let Q := WithLp 2 (Fin 2 → ℝ)
    let K : Fin 2 → (Q × Q) → ℝ := fun i z ↦
      match i with
      | ⟨0, _⟩ => (1 / 2 : ℝ) * (z.2.ofLp 0) ^ 2
      | ⟨1, _⟩ => (1 / 2 : ℝ) * (1 + (z.1.ofLp 0) ^ 2) * (z.2.ofLp 1) ^ 2
    let V : Q → ℝ := fun q ↦ (1 / 2 : ℝ) * ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2)
    IsHierarchicalKinetic K ∧
      (∀ i : Fin 2, ContDiff ℝ ∞ (K i)) ∧
      ContDiff ℝ ∞ V ∧
      (∀ (h : ℝ) (z : Q × Q),
        SeparableSplitting.IsSymplecticFDerivAt
          (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
            (hierarchicalPotentialGV V) h) z) ∧
      SymmetricComposition.HasSmoothLocalOrderFor (hierarchicalHamVec K V) 2
        (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
          (hierarchicalPotentialGV V)) ∧
      SymmetricComposition.HasSmoothLocalOrderFor (hierarchicalHamVec K V) 4
        (yoshidaTripleStep
          (hierarchicalSplittingStepLp (hierarchicalKineticGp K) (hierarchicalKineticGq K)
            (hierarchicalPotentialGV V))) := by
  intro Q K V
  have hK : IsHierarchicalKinetic K := by
    intro i q q' p p' hq hp
    fin_cases i
    · change p'.ofLp 0 = p.ofLp 0 at hp
      simp only [K, hp]
    · have hq0 : q'.ofLp 0 = q.ofLp 0 := hq 0 (by decide)
      change p'.ofLp 1 = p.ofLp 1 at hp
      simp only [K, hq0, hp]
  have hproj : ∀ k : Fin 2, ContDiff ℝ ∞ (fun q : Q ↦ q.ofLp k) := fun k ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).contDiff
  have hKd : ∀ i : Fin 2, ContDiff ℝ ∞ (K i) := by
    intro i
    fin_cases i
    · exact contDiff_const.mul (((hproj 0).comp contDiff_snd).pow 2)
    · exact (contDiff_const.mul
        (contDiff_const.add (((hproj 0).comp contDiff_fst).pow 2))).mul
        (((hproj 1).comp contDiff_snd).pow 2)
  have hV : ContDiff ℝ ∞ V :=
    contDiff_const.mul (((hproj 0).pow 2).add ((hproj 1).pow 2))
  refine ⟨hK, hKd, hV,
    hK.isSymplecticFDerivAt_hierarchicalSplittingStepLp_of_contDiff
      (fun i ↦ (hKd i).of_le (by simp)) (hV.of_le (by simp)),
    hK.hasSmoothLocalOrderFor_two_hierarchicalSplittingStepLp hKd hV,
    hK.hasSmoothLocalOrderFor_four_yoshidaTripleStep hKd hV⟩

end HamiltonianWitness

end HierarchicalSplitting
