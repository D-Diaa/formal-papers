module

public import PaperLib.Geometry.Manifold.PoissonManifold.EuclideanDarboux
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Coordinate Legendre Transform and Symplectic-Darboux Equivalence on Euclidean Space

For a finite coordinate index type `ι : Type*` (`[Fintype ι]`), this module connects the
coordinate-free strong-dual cotangent symplectic Hamiltonian mechanics on
`EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)`
(`TauCeti.strongDualCotangentSymplecticForm`, `TauCeti.linearLegendreMap`,
`TauCeti.legendreHamiltonian`, `TauCeti.IsActionStationary`) with the canonical coordinate Darboux
Poisson bracket `EuclideanSpace.darbouxBracket ι` on `EuclideanSpace ℝ (ι ⊕ ι)`:

1. **Canonical phase-space identification**: `EuclideanSpace.euclideanPhaseCLE ι` identifies
   `EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)` continuously and linearly with
   `EuclideanSpace ℝ (ι ⊕ ι)` via `(q, p) ↦ (q_i, p(e_i))_{i ∈ ι}`, together with smooth maps
   `euclideanPhaseContMDiff ι` and `euclideanPhaseSymmContMDiff ι`.
2. **Symplectic–Darboux equivalence**: under `euclideanPhaseCLE ι`, the Hamiltonian vector field of
   `strongDualCotangentSymplecticForm` and its symplectic Poisson bracket coincide identically with
   the coordinate Darboux bracket `EuclideanSpace.darbouxBracket ι` and its negative Hamiltonian
   vector field (`darbouxBracket_comp_euclideanPhaseContMDiff`,
   `darbouxBracket_eq_strongDualPoissonBracket`).
3. **Variational principle, Legendre equivalence, and coordinate Hamilton/Euler–Lagrange ODEs**:
   coordinate stationary-action principle (`coordinate_isActionStationary_iff_eulerLagrange`),
   coordinate characterization of `strongDualCotangentSymplecticForm.hamiltonianVectorField` ODEs,
   coordinate Legendre transform `linearLegendreMap` and `legendreHamiltonian`, exact equivalence
   between coordinate Hamilton's equations on the Legendre lift and coordinate Euler–Lagrange
   (`coordinate_hasDerivAt_linearLegendreMap_iff`), velocity recovery
   (`coordinate_hasDerivAt_fst_of_hamiltonEquations`), trajectory Euler–Lagrange corollary
   (`coordinate_eulerLagrange_of_hamiltonEquations`), and the kinetic-minus-potential system
   `H(q, p) = ‖p‖² / (2m) + U(q)`.

## Main declarations

- `EuclideanSpace.euclideanPhaseCLE`, `EuclideanSpace.euclideanPhaseCLE_def`,
  `EuclideanSpace.euclideanPhaseCLE_apply_inl`, `EuclideanSpace.euclideanPhaseCLE_apply_inr`,
  `EuclideanSpace.euclideanPhaseCLE_symm_fst_apply`,
  `EuclideanSpace.euclideanPhaseCLE_symm_snd_basisFun`,
  `EuclideanSpace.euclideanPhaseCLE_symm_snd_apply`,
  `EuclideanSpace.euclideanPhaseContMDiff`, `EuclideanSpace.euclideanPhaseContMDiff_def`,
  `EuclideanSpace.euclideanPhaseContMDiff_apply`, `EuclideanSpace.euclideanPhaseSymmContMDiff`,
  `EuclideanSpace.euclideanPhaseSymmContMDiff_def`,
  `EuclideanSpace.euclideanPhaseSymmContMDiff_apply`.
- `EuclideanSpace.strongDualCotangentSymplecticForm_hamiltonianVectorField_fst_apply`,
  `EuclideanSpace.strongDualCotangentSymplecticForm_hamiltonianVectorField_snd_basisFun`,
  `EuclideanSpace.euclideanPhaseCLE_hamiltonianVectorField_comp`,
  `EuclideanSpace.darbouxBracket_comp_euclideanPhaseContMDiff`,
  `EuclideanSpace.darbouxBracket_eq_strongDualPoissonBracket`.
- `EuclideanSpace.coordinate_isActionStationary_iff_eulerLagrange`,
  `EuclideanSpace.hasDerivAt_strongDualHamilton_iff_coordinate`,
  `EuclideanSpace.coordinate_linearLegendreMap_basisFun`,
  `EuclideanSpace.coordinate_legendreHamiltonian_apply`,
  `EuclideanSpace.coordinate_hasDerivAt_linearLegendreMap_iff`,
  `EuclideanSpace.coordinate_hasDerivAt_fst_of_hamiltonEquations`,
  `EuclideanSpace.coordinate_eulerLagrange_of_hamiltonEquations`,
  `EuclideanSpace.coordinate_kineticMinusPotential_hamiltonEquations`.
-/

public section

open Filter InnerProductSpace Manifold TauCeti
open scoped ContDiff RealInnerProductSpace Topology

namespace EuclideanSpace

section PhaseSpaceEquiv

private noncomputable def coordCLM (ι : Type*) (i : ι) : StrongDual ℝ (EuclideanSpace ℝ ι) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply (ι : Type*) (i : ι) (q : EuclideanSpace ℝ ι) :
    coordCLM ι i q = q i := rfl

private lemma strongDual_eq_sum_coordCLM {ι : Type*} [Fintype ι]
    (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    φ = ∑ i : ι, φ (EuclideanSpace.basisFun ι ℝ i) • coordCLM ι i := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, coordCLM_apply]
  have hv : v = ∑ i : ι, v i • EuclideanSpace.basisFun ι ℝ i := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasDerivAt_strongDual_iff_coordinate {ι : Type*} [Fintype ι]
    (f : ℝ → StrongDual ℝ (EuclideanSpace ℝ ι)) (f' : StrongDual ℝ (EuclideanSpace ℝ ι))
    (t : ℝ) :
    HasDerivAt f f' t ↔
      ∀ i : ι, HasDerivAt (fun s ↦ f s (EuclideanSpace.basisFun ι ℝ i))
        (f' (EuclideanSpace.basisFun ι ℝ i)) t := by
  constructor
  · intro h i
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.basisFun ι ℝ i)).hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have hsum :
        HasDerivAt (fun s ↦ ∑ i : ι, f s (EuclideanSpace.basisFun ι ℝ i) • coordCLM ι i)
          (∑ i : ι, f' (EuclideanSpace.basisFun ι ℝ i) • coordCLM ι i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (coordCLM ι i)
    simpa only [← strongDual_eq_sum_coordCLM] using hsum

variable (ι : Type*) [Fintype ι]

private lemma basisFun_inner_basisFun [DecidableEq ι] (i j : ι) :
    ⟪EuclideanSpace.basisFun ι ℝ i, EuclideanSpace.basisFun ι ℝ j⟫_ℝ =
      if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun ι ℝ).orthonormal i j

/-- Canonical continuous linear equivalence identifying
`EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)` with `EuclideanSpace ℝ (ι ⊕ ι)` via
`Sum.inl i ↦ q i` and `Sum.inr i ↦ p (EuclideanSpace.basisFun ι ℝ i)`. -/
noncomputable def euclideanPhaseCLE :
    (EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) ≃L[ℝ]
      EuclideanSpace ℝ (ι ⊕ ι) :=
  let eSum := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ ι ↦ ℝ)
  let eQ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  { toFun := fun z ↦
      eSum.symm (Sum.elim (fun i ↦ z.1 i) (fun i ↦ z.2 (EuclideanSpace.basisFun ι ℝ i)))
    invFun := fun x ↦
      (eQ.symm (fun i ↦ x (Sum.inl i)), ∑ i : ι, x (Sum.inr i) • coordCLM ι i)
    map_add' := fun _ _ ↦ by
      ext s
      rcases s with i | i <;> rfl
    map_smul' := fun _ _ ↦ by
      ext s
      rcases s with i | i <;> rfl
    left_inv := fun z ↦ by
      ext
      · rfl
      · rename_i v
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, coordCLM_apply]
        have hv : v = ∑ i : ι, v i • EuclideanSpace.basisFun ι ℝ i := by
          simpa only [EuclideanSpace.basisFun_repr] using
            ((EuclideanSpace.basisFun ι ℝ).sum_repr v).symm
        conv_rhs => rw [hv]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    right_inv := fun x ↦ by
      classical
      ext s
      rcases s with i | j
      · rfl
      · change (∑ i : ι, x (Sum.inr i) • coordCLM ι i) (EuclideanSpace.basisFun ι ℝ j) =
            x (Sum.inr j)
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, coordCLM_apply, EuclideanSpace.basisFun_apply]
        simp [eq_comm]
    continuous_toFun := by
      refine eSum.symm.continuous.comp (continuous_pi fun s ↦ ?_)
      rcases s with i | i
      · change Continuous fun z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) ↦ z.1 i
        exact (coordCLM ι i).continuous.comp continuous_fst
      · change Continuous fun z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) ↦
          z.2 (EuclideanSpace.basisFun ι ℝ i)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun ι ℝ i)).continuous.comp
          continuous_snd
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · refine eQ.symm.continuous.comp (continuous_pi fun i ↦ ?_)
        change Continuous fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (Sum.inl i)
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι ↦ ℝ) (Sum.inl i)).comp
          eSum.toContinuousLinearMap).continuous
      · have hcont_sum : ∀ s : Finset ι,
            Continuous fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
              ∑ i ∈ s, x (Sum.inr i) • coordCLM ι i := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert i s his ih =>
            simp only [Finset.sum_insert his]
            have hi : Continuous fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ x (Sum.inr i) :=
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι ↦ ℝ) (Sum.inr i)).comp
                eSum.toContinuousLinearMap).continuous
            exact (hi.smul continuous_const).add ih
        exact hcont_sum Finset.univ }

/-- Smooth phase-space equivalence `(q, p) ↦ (q, p(e_•))` as a `C^∞` map. -/
noncomputable def euclideanPhaseContMDiff :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)),
      EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι);
      𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι)⟯ :=
  ⟨euclideanPhaseCLE ι, (euclideanPhaseCLE ι).toContinuousLinearMap.contDiff.contMDiff⟩

/-- Inverse smooth phase-space equivalence as a `C^∞` map. -/
noncomputable def euclideanPhaseSymmContMDiff :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι);
      𝓘(ℝ, EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)),
      EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)⟯ :=
  ⟨(euclideanPhaseCLE ι).symm,
    (euclideanPhaseCLE ι).symm.toContinuousLinearMap.contDiff.contMDiff⟩

/-- Definitional expansion of `euclideanPhaseContMDiff ι`. -/
theorem euclideanPhaseContMDiff_def :
    euclideanPhaseContMDiff ι =
      ⟨euclideanPhaseCLE ι,
        (euclideanPhaseCLE ι).toContinuousLinearMap.contDiff.contMDiff⟩ := by
  rfl

/-- Definitional expansion of `euclideanPhaseSymmContMDiff ι`. -/
theorem euclideanPhaseSymmContMDiff_def :
    euclideanPhaseSymmContMDiff ι =
      ⟨(euclideanPhaseCLE ι).symm,
        (euclideanPhaseCLE ι).symm.toContinuousLinearMap.contDiff.contMDiff⟩ := by
  rfl

/-- Pointwise application of `euclideanPhaseContMDiff ι`. -/
@[simp] theorem euclideanPhaseContMDiff_apply
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) :
    euclideanPhaseContMDiff ι z = euclideanPhaseCLE ι z := by
  rfl

/-- Pointwise application of `euclideanPhaseSymmContMDiff ι`. -/
@[simp] theorem euclideanPhaseSymmContMDiff_apply (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    euclideanPhaseSymmContMDiff ι x = (euclideanPhaseCLE ι).symm x := by
  rfl

variable {ι}

/-- Definitional expansion of `euclideanPhaseCLE ι` on a point `(q, p)`. -/
theorem euclideanPhaseCLE_def (q : EuclideanSpace ℝ ι) (p : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    euclideanPhaseCLE ι (q, p) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ ι ↦ ℝ)).symm
        (Sum.elim (fun i ↦ q i) (fun i ↦ p (EuclideanSpace.basisFun ι ℝ i))) := by
  rfl

/-- Evaluation of `euclideanPhaseCLE ι z` on position coordinates `Sum.inl i`. -/
@[simp] theorem euclideanPhaseCLE_apply_inl
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    euclideanPhaseCLE ι z (Sum.inl i) = z.1 i := by
  rfl

/-- Evaluation of `euclideanPhaseCLE ι z` on momentum coordinates `Sum.inr i`. -/
@[simp] theorem euclideanPhaseCLE_apply_inr
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    euclideanPhaseCLE ι z (Sum.inr i) = z.2 (EuclideanSpace.basisFun ι ℝ i) := by
  rfl

/-- Position coordinate extraction from `(euclideanPhaseCLE ι).symm x`. -/
@[simp] theorem euclideanPhaseCLE_symm_fst_apply (x : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    ((euclideanPhaseCLE ι).symm x).1 i = x (Sum.inl i) := by
  rfl

/-- Momentum basis evaluation of `(euclideanPhaseCLE ι).symm x`. -/
@[simp] theorem euclideanPhaseCLE_symm_snd_basisFun (x : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    ((euclideanPhaseCLE ι).symm x).2 (EuclideanSpace.basisFun ι ℝ i) = x (Sum.inr i) := by
  classical
  have h := euclideanPhaseCLE_apply_inr (ι := ι) ((euclideanPhaseCLE ι).symm x) i
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- General covector evaluation of `(euclideanPhaseCLE ι).symm x`. -/
theorem euclideanPhaseCLE_symm_snd_apply (x : EuclideanSpace ℝ (ι ⊕ ι))
    (v : EuclideanSpace ℝ ι) :
    ((euclideanPhaseCLE ι).symm x).2 v = ∑ i : ι, x (Sum.inr i) * v i := by
  change (∑ i : ι, x (Sum.inr i) • coordCLM ι i) v = ∑ i : ι, x (Sum.inr i) * v i
  simp [coordCLM_apply]

/-- `euclideanPhaseCLE ι` maps `(e_i, 0)` to `e_{Sum.inl i}`. -/
@[simp] theorem euclideanPhaseCLE_basisFun_zero (i : ι) :
    euclideanPhaseCLE ι (EuclideanSpace.basisFun ι ℝ i, 0) =
      EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i) := by
  classical
  ext s
  rcases s with j | j <;> simp [EuclideanSpace.basisFun_apply]

/-- `euclideanPhaseCLE ι` maps `(0, toDual e_i)` to `e_{Sum.inr i}`. -/
@[simp] theorem euclideanPhaseCLE_zero_toDual_basisFun (i : ι) :
    euclideanPhaseCLE ι
        (0, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (EuclideanSpace.basisFun ι ℝ i)) =
      EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i) := by
  classical
  ext s
  rcases s with j | j
  · simp [EuclideanSpace.basisFun_apply]
  · rw [euclideanPhaseCLE_apply_inr, InnerProductSpace.toDual_apply_apply,
      basisFun_inner_basisFun, EuclideanSpace.basisFun_apply]
    simp [eq_comm]

end PhaseSpaceEquiv

/-! ### Symplectic–Darboux equivalence -/

section SymplecticDarboux

variable {ι : Type*} [Fintype ι]

/-- Position component of `strongDualCotangentSymplecticForm.hamiltonianVectorField K z`:
`(X_K(z)).1 i = dK_z(0, e_i^*)`. -/
theorem strongDualCotangentSymplecticForm_hamiltonianVectorField_fst_apply
    (K : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → ℝ)
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField K z).1 i =
      fderiv ℝ K z (0,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (EuclideanSpace.basisFun ι ℝ i)) := by
  have h := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    TauCeti.strongDualCotangentSymplecticForm K z
    (0, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (EuclideanSpace.basisFun ι ℝ i))
  rw [TauCeti.strongDualCotangentSymplecticForm_apply] at h
  dsimp only at h
  rw [map_zero, sub_zero, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.basisFun_inner] at h
  exact h

/-- Momentum component of `strongDualCotangentSymplecticForm.hamiltonianVectorField K z`:
`(X_K(z)).2 (e_i) = -dK_z(e_i, 0)`. -/
theorem strongDualCotangentSymplecticForm_hamiltonianVectorField_snd_basisFun
    (K : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → ℝ)
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) (i : ι) :
    (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField K z).2
        (EuclideanSpace.basisFun ι ℝ i) =
      -fderiv ℝ K z (EuclideanSpace.basisFun ι ℝ i, 0) := by
  have h := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    TauCeti.strongDualCotangentSymplecticForm K z (EuclideanSpace.basisFun ι ℝ i, 0)
  rw [TauCeti.strongDualCotangentSymplecticForm_apply] at h
  dsimp only at h
  rw [zero_apply, zero_sub] at h
  linarith

/-- Under `euclideanPhaseCLE ι`, the symplectic Hamiltonian vector field of
`F ∘ euclideanPhaseCLE ι` equals the Darboux Hamiltonian vector field of `-F`:
`e(X_{F ∘ e}(z)) = ∑ k, (∂_{p_k} F(e z) • e_{q_k} - ∂_{q_k} F(e z) • e_{p_k})`. -/
theorem euclideanPhaseCLE_hamiltonianVectorField_comp
    {F : EuclideanSpace ℝ (ι ⊕ ι) → ℝ}
    {z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)}
    (hF : DifferentiableAt ℝ F (euclideanPhaseCLE ι z)) :
    euclideanPhaseCLE ι
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (F ∘ euclideanPhaseCLE ι) z) =
      ∑ k : ι,
        (fderiv ℝ F (euclideanPhaseCLE ι z) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) •
            EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k) -
          fderiv ℝ F (euclideanPhaseCLE ι z) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl k)) •
            EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr k)) := by
  classical
  have hcomp (v : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) :
      fderiv ℝ (F ∘ euclideanPhaseCLE ι) z v =
        fderiv ℝ F (euclideanPhaseCLE ι z) (euclideanPhaseCLE ι v) := by
    have hf := (hF.hasFDerivAt.comp z (euclideanPhaseCLE ι).hasFDerivAt).fderiv
    rw [hf, ContinuousLinearMap.comp_apply]
    rfl
  ext s
  rcases s with i | i
  · rw [euclideanPhaseCLE_apply_inl,
      strongDualCotangentSymplecticForm_hamiltonianVectorField_fst_apply, hcomp,
      euclideanPhaseCLE_zero_toDual_basisFun]
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  · rw [euclideanPhaseCLE_apply_inr,
      strongDualCotangentSymplecticForm_hamiltonianVectorField_snd_basisFun, hcomp,
      euclideanPhaseCLE_basisFun_zero]
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- Symplectic Poisson bracket on `EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)`
pulls back `EuclideanSpace.darbouxBracket ι` along `euclideanPhaseContMDiff ι`. -/
theorem darbouxBracket_comp_euclideanPhaseContMDiff
    (F G : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (z : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
        (F.comp (euclideanPhaseContMDiff ι)) (G.comp (euclideanPhaseContMDiff ι)) z =
      darbouxBracket ι F G (euclideanPhaseCLE ι z) := by
  have hF : DifferentiableAt ℝ F (euclideanPhaseCLE ι z) :=
    (F.contMDiff.mdifferentiableAt (by simp)).differentiableAt
  have hG : DifferentiableAt ℝ G (euclideanPhaseCLE ι z) :=
    (G.contMDiff.mdifferentiableAt (by simp)).differentiableAt
  have hF_fun : ⇑(F.comp (euclideanPhaseContMDiff ι)) = F ∘ euclideanPhaseCLE ι := rfl
  have hG_fun : ⇑(G.comp (euclideanPhaseContMDiff ι)) = G ∘ euclideanPhaseCLE ι := rfl
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hF_fun, hG_fun]
  have hf : fderiv ℝ (F ∘ euclideanPhaseCLE ι) z
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (G ∘ euclideanPhaseCLE ι) z) =
      fderiv ℝ F (euclideanPhaseCLE ι z)
        (euclideanPhaseCLE ι (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (G ∘ euclideanPhaseCLE ι) z)) := by
    have hd := (hF.hasFDerivAt.comp z (euclideanPhaseCLE ι).hasFDerivAt).fderiv
    rw [hd, ContinuousLinearMap.comp_apply]
    rfl
  rw [hf, euclideanPhaseCLE_hamiltonianVectorField_comp hG, darbouxBracket_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Canonical Darboux Poisson bracket on `EuclideanSpace ℝ (ι ⊕ ι)` coincides with the cotangent
symplectic Poisson bracket evaluated via `(euclideanPhaseCLE ι).symm`. -/
theorem darbouxBracket_eq_strongDualPoissonBracket
    (F G : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (ι ⊕ ι)), EuclideanSpace ℝ (ι ⊕ ι); ℝ⟯)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    darbouxBracket ι F G x =
      TauCeti.strongDualCotangentSymplecticForm.poissonBracket
        (F.comp (euclideanPhaseContMDiff ι)) (G.comp (euclideanPhaseContMDiff ι))
        ((euclideanPhaseCLE ι).symm x) := by
  rw [darbouxBracket_comp_euclideanPhaseContMDiff, ContinuousLinearEquiv.apply_symm_apply]

end SymplecticDarboux

/-! ### Coordinate Hamilton's equations and the Legendre transform -/

section CoordinateEulerLagrange

variable {ι : Type*} [Fintype ι]

/-- A phase-space trajectory `γ : ℝ → EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)` is
tangent to `strongDualCotangentSymplecticForm.hamiltonianVectorField K` at `t` iff
`euclideanPhaseCLE ι ∘ γ` solves coordinate Hamilton's equations for
`K ∘ (euclideanPhaseCLE ι).symm`. -/
theorem hasDerivAt_strongDualHamilton_iff_coordinate
    {K : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)} {t : ℝ}
    (hK : DifferentiableAt ℝ K (γ t)) :
    HasDerivAt γ
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField K (γ t)) t ↔
      ∀ i : ι,
        HasDerivAt (fun s ↦ (γ s).1 i)
          (fderiv ℝ (K ∘ (euclideanPhaseCLE ι).symm) (euclideanPhaseCLE ι (γ t))
            (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
        HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.basisFun ι ℝ i))
          (-fderiv ℝ (K ∘ (euclideanPhaseCLE ι).symm) (euclideanPhaseCLE ι (γ t))
            (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t := by
  let e := euclideanPhaseCLE ι
  have he0 : HasFDerivAt (K ∘ e.symm)
      ((fderiv ℝ K (e.symm (e (γ t)))).comp e.symm.toContinuousLinearMap) (e (γ t)) :=
    (by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hK.hasFDerivAt :
        HasFDerivAt K (fderiv ℝ K (e.symm (e (γ t)))) (e.symm (e (γ t)))).comp (e (γ t))
      e.symm.hasFDerivAt
  have he : HasFDerivAt (K ∘ e.symm)
      ((fderiv ℝ K (γ t)).comp e.symm.toContinuousLinearMap) (e (γ t)) := by
    rwa [ContinuousLinearEquiv.symm_apply_apply] at he0
  have hcomp_inl (i : ι) :
      fderiv ℝ (K ∘ e.symm) (e (γ t)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i)) =
        fderiv ℝ K (γ t) (EuclideanSpace.basisFun ι ℝ i, 0) := by
    rw [he.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← euclideanPhaseCLE_basisFun_zero i, ContinuousLinearEquiv.symm_apply_apply]
  have hcomp_inr (i : ι) :
      fderiv ℝ (K ∘ e.symm) (e (γ t)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i)) =
        fderiv ℝ K (γ t) (0,
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (EuclideanSpace.basisFun ι ℝ i)) := by
    rw [he.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ← euclideanPhaseCLE_zero_toDual_basisFun i, ContinuousLinearEquiv.symm_apply_apply]
  have hf_equiv :
      HasDerivAt γ (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField K (γ t)) t ↔
        HasDerivAt (fun s ↦ e (γ s))
          (e (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField K (γ t))) t := by
    constructor
    · intro h
      exact e.hasFDerivAt.comp_hasDerivAt t h
    · intro h
      have h' := e.symm.hasFDerivAt.comp_hasDerivAt t h
      have hfn : (fun x ↦ e.symm (e (γ x))) = γ := funext fun x ↦ e.symm_apply_apply (γ x)
      change HasDerivAt (fun x ↦ e.symm (e (γ x)))
        (e.symm (e (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField K (γ t))))
        t at h'
      rw [hfn, e.symm_apply_apply] at h'
      exact h'
  rw [hf_equiv]
  let eSum := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ ι ↦ ℝ)
  have hvec (v : EuclideanSpace ℝ (ι ⊕ ι)) :
      HasDerivAt (fun s ↦ e (γ s)) v t ↔
        ∀ k : ι ⊕ ι, HasDerivAt (fun s ↦ e (γ s) k) (v k) t := by
    constructor
    · intro h k
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι ↦ ℝ) k).comp
        eSum.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h
    · intro h
      have hsum :
          HasDerivAt (fun s ↦ ∑ k : ι ⊕ ι, e (γ s) k • EuclideanSpace.basisFun (ι ⊕ ι) ℝ k)
            (∑ k : ι ⊕ ι, v k • EuclideanSpace.basisFun (ι ⊕ ι) ℝ k) t :=
        HasDerivAt.fun_sum fun k _ ↦ (h k).smul_const (EuclideanSpace.basisFun (ι ⊕ ι) ℝ k)
      have hrepr (y : EuclideanSpace ℝ (ι ⊕ ι)) :
          (∑ k : ι ⊕ ι, y k • EuclideanSpace.basisFun (ι ⊕ ι) ℝ k) = y := by
        simpa only [EuclideanSpace.basisFun_repr] using
          (EuclideanSpace.basisFun (ι ⊕ ι) ℝ).sum_repr y
      simpa only [hrepr] using hsum
  rw [hvec]
  constructor
  · intro h i
    have hi1 := h (Sum.inl i)
    have hi2 := h (Sum.inr i)
    dsimp only [e] at hi1 hi2
    rw [euclideanPhaseCLE_apply_inl,
      strongDualCotangentSymplecticForm_hamiltonianVectorField_fst_apply] at hi1
    rw [euclideanPhaseCLE_apply_inr,
      strongDualCotangentSymplecticForm_hamiltonianVectorField_snd_basisFun] at hi2
    exact ⟨(hcomp_inr i).symm ▸ hi1, by rw [hcomp_inl i]; exact hi2⟩
  · intro h k
    dsimp only [e]
    rcases k with i | i
    · rw [euclideanPhaseCLE_apply_inl,
        strongDualCotangentSymplecticForm_hamiltonianVectorField_fst_apply, ← hcomp_inr i]
      exact (h i).1
    · rw [euclideanPhaseCLE_apply_inr,
        strongDualCotangentSymplecticForm_hamiltonianVectorField_snd_basisFun, ← hcomp_inl i]
      exact (h i).2

/-- Coordinate formula `p_i = ∂_{v_i} L(q, v)` for the Legendre map `TauCeti.linearLegendreMap`. -/
theorem coordinate_linearLegendreMap_basisFun
    (L : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (q v : EuclideanSpace ℝ ι) (i : ι) :
    (TauCeti.linearLegendreMap L (q, v)).2 (EuclideanSpace.basisFun ι ℝ i) =
      fderiv ℝ (fun u ↦ L (q, u)) v (EuclideanSpace.basisFun ι ℝ i) := by
  rw [TauCeti.linearLegendreMap_snd]

/-- Coordinate formula `H(q, p) = ∑ i, p_i w_i(q, p) - L(q, w(q, p))` for the Legendre
Hamiltonian `TauCeti.legendreHamiltonian`. -/
theorem coordinate_legendreHamiltonian_apply
    (L : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (w : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι)
    (q : EuclideanSpace ℝ ι) (p : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    TauCeti.legendreHamiltonian L w (q, p) =
      (∑ i : ι, p (EuclideanSpace.basisFun ι ℝ i) * w (q, p) i) - L (q, w (q, p)) := by
  rw [TauCeti.legendreHamiltonian_apply]
  congr 1
  have hw : w (q, p) = ∑ i : ι, w (q, p) i • EuclideanSpace.basisFun ι ℝ i := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr (w (q, p))).symm
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Coordinate Hamilton's principle of stationary action**: for `2 ≤ n ≤ ∞`, a `C^n` curve
`q` on `[a, b]` is a stationary point of the Lagrangian action `∫ t in a..b, L t (q t, q' t)`
among fixed-endpoint `C^n` variations iff `q` solves the coordinate Euler–Lagrange equations
`d/dt (∂_{v_i} L(t, q, q')) = ∂_{q_i} L(t, q, q')` on `(a, b)`. -/
theorem coordinate_isActionStationary_iff_eulerLagrange
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {L : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {q : ℝ → EuclideanSpace ℝ ι} {a b : ℝ}
    (hq : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 (Function.uncurry L) (t, (q t, deriv q t))) :
    TauCeti.IsActionStationary n L q a b ↔
      ∀ t ∈ Set.uIoo a b, ∀ i : ι,
        HasDerivAt
          (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s)
            (EuclideanSpace.basisFun ι ℝ i))
          (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t)
            (EuclideanSpace.basisFun ι ℝ i)) t := by
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  refine forall₂_congr fun t _ ↦ ?_
  exact hasDerivAt_strongDual_iff_coordinate _ _ t

/-- **Coordinate Legendre equivalence (Euler–Lagrange ↔ Hamilton's equations)**:
if `w` recovers velocity `v(t)` from the Legendre lift `linearLegendreMap L (q t, v t)` at `t`,
then `s ↦ linearLegendreMap L (q s, v s)` solves coordinate Hamilton's equations for
`legendreHamiltonian L w` at `t` iff `q'(t) = v(t)` and the coordinate Euler–Lagrange equations
hold along `(q, v)` at `t`. -/
theorem coordinate_hasDerivAt_linearLegendreMap_iff
    {L : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {q v : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hw : DifferentiableAt ℝ w (TauCeti.linearLegendreMap L (q t, v t)))
    (hL : DifferentiableAt ℝ L (q t, v t))
    (hwv : w (TauCeti.linearLegendreMap L (q t, v t)) = v t) :
    (∀ i : ι,
        HasDerivAt (fun s ↦ (TauCeti.linearLegendreMap L (q s, v s)).1 i)
          (fderiv ℝ (TauCeti.legendreHamiltonian L w ∘ (euclideanPhaseCLE ι).symm)
            (euclideanPhaseCLE ι (TauCeti.linearLegendreMap L (q t, v t)))
            (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
        HasDerivAt
          (fun s ↦ (TauCeti.linearLegendreMap L (q s, v s)).2
            (EuclideanSpace.basisFun ι ℝ i))
          (-fderiv ℝ (TauCeti.legendreHamiltonian L w ∘ (euclideanPhaseCLE ι).symm)
            (euclideanPhaseCLE ι (TauCeti.linearLegendreMap L (q t, v t)))
            (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t) ↔
      ∀ i : ι,
        HasDerivAt (fun s ↦ q s i) (v t i) t ∧
        HasDerivAt
          (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s) (EuclideanSpace.basisFun ι ℝ i))
          (fderiv ℝ (fun y ↦ L (y, v t)) (q t) (EuclideanSpace.basisFun ι ℝ i)) t := by
  have hL' :
      DifferentiableAt ℝ L
        ((TauCeti.linearLegendreMap L (q t, v t)).1,
          w (TauCeti.linearLegendreMap L (q t, v t))) := by
    simpa [TauCeti.linearLegendreMap_fst, hwv] using hL
  have hp :
      fderiv ℝ (fun u ↦ L ((TauCeti.linearLegendreMap L (q t, v t)).1, u))
          (w (TauCeti.linearLegendreMap L (q t, v t))) =
        (TauCeti.linearLegendreMap L (q t, v t)).2 := by
    simp [TauCeti.linearLegendreMap_fst, TauCeti.linearLegendreMap_snd, hwv]
  have hH_diff :
      DifferentiableAt ℝ (TauCeti.legendreHamiltonian L w)
        (TauCeti.linearLegendreMap L (q t, v t)) :=
    (TauCeti.hasFDerivAt_legendreHamiltonian hw hL' hp).differentiableAt
  have hq_coord :
      HasDerivAt q (v t) t ↔ ∀ i : ι, HasDerivAt (fun s ↦ q s i) (v t i) t := by
    constructor
    · intro h i
      exact (coordCLM ι i).hasFDerivAt.comp_hasDerivAt t h
    · intro h
      have hsum :
          HasDerivAt (fun s ↦ ∑ i : ι, q s i • EuclideanSpace.basisFun ι ℝ i)
            (∑ i : ι, v t i • EuclideanSpace.basisFun ι ℝ i) t :=
        HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.basisFun ι ℝ i)
      have hrepr (y : EuclideanSpace ℝ ι) :
          (∑ i : ι, y i • EuclideanSpace.basisFun ι ℝ i) = y := by
        simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun ι ℝ).sum_repr y
      simpa only [hrepr] using hsum
  rw [← hasDerivAt_strongDualHamilton_iff_coordinate
      (γ := fun s ↦ TauCeti.linearLegendreMap L (q s, v s)) hH_diff,
    TauCeti.hasDerivAt_linearLegendreMap_iff hw hL hwv, hq_coord,
    hasDerivAt_strongDual_iff_coordinate _ _ t, forall_and]

/-- **Second-order velocity recovery**: if `γ(t) = (q(t), p(t))` solves coordinate Hamilton's
equations for `TauCeti.legendreHamiltonian L w` at `t` with `∂_v L(q t, w(γ t)) = p(t)`, then
`HasDerivAt (fun s ↦ (γ s).1) (w (γ t)) t`. -/
theorem coordinate_hasDerivAt_fst_of_hamiltonEquations
    {L : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {γ : ℝ → EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)} {t : ℝ}
    (hγ : ∀ i : ι,
      HasDerivAt (fun s ↦ (γ s).1 i)
        (fderiv ℝ (TauCeti.legendreHamiltonian L w ∘ (euclideanPhaseCLE ι).symm)
          (euclideanPhaseCLE ι (γ t)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
      HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.basisFun ι ℝ i))
        (-fderiv ℝ (TauCeti.legendreHamiltonian L w ∘ (euclideanPhaseCLE ι).symm)
          (euclideanPhaseCLE ι (γ t)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t)
    (hw_diff : DifferentiableAt ℝ w (γ t))
    (hL_diff : DifferentiableAt ℝ L ((γ t).1, w (γ t)))
    (hp : fderiv ℝ (fun v ↦ L ((γ t).1, v)) (w (γ t)) = (γ t).2) :
    HasDerivAt (fun s ↦ (γ s).1) (w (γ t)) t := by
  have hH_diff : DifferentiableAt ℝ (TauCeti.legendreHamiltonian L w) (γ t) :=
    (TauCeti.hasFDerivAt_legendreHamiltonian hw_diff hL_diff hp).differentiableAt
  have hHam :
      HasDerivAt γ
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian L w) (γ t)) t :=
    (hasDerivAt_strongDualHamilton_iff_coordinate hH_diff).mpr hγ
  exact TauCeti.hasDerivAt_fst_of_hasDerivAt_hamiltonianVectorField hHam hw_diff hL_diff hp

/-- **Euler–Lagrange equations from coordinate Hamilton's equations**: if `γ(s) = (q(s), p(s))`
solves coordinate Hamilton's equations for `K = TauCeti.legendreHamiltonian L w` near `t` under
the Legendre inversion relation `∂_v L(q s, w(γ s)) = p s`, then `w(γ s) = q'(s)` holds near
`t` and `q(t)` solves coordinate Euler–Lagrange
`d/dt (∂_{v_i} L(q, q')) = ∂_{q_i} L(q, q')`. -/
theorem coordinate_eulerLagrange_of_hamiltonEquations
    {L : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {γ : ℝ → EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, ∀ i : ι,
      HasDerivAt (fun r ↦ (γ r).1 i)
        (fderiv ℝ (TauCeti.legendreHamiltonian L w ∘ (euclideanPhaseCLE ι).symm)
          (euclideanPhaseCLE ι (γ s)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) s ∧
      HasDerivAt (fun r ↦ (γ r).2 (EuclideanSpace.basisFun ι ℝ i))
        (-fderiv ℝ (TauCeti.legendreHamiltonian L w ∘ (euclideanPhaseCLE ι).symm)
          (euclideanPhaseCLE ι (γ s)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) s)
    (hw_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ w (γ s))
    (hL_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ L ((γ s).1, w (γ s)))
    (hp : ∀ᶠ s in 𝓝 t, fderiv ℝ (fun v ↦ L ((γ s).1, v)) (w (γ s)) = (γ s).2) :
    ∀ i : ι,
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ L ((γ s).1, v)) (deriv (fun r ↦ (γ r).1) s)
          (EuclideanSpace.basisFun ι ℝ i))
        (fderiv ℝ (fun y ↦ L (y, deriv (fun r ↦ (γ r).1) t)) (γ t).1
          (EuclideanSpace.basisFun ι ℝ i)) t := by
  have hwq : ∀ᶠ s in 𝓝 t, w (γ s) = deriv (fun r ↦ (γ r).1) s := by
    filter_upwards [hγ, hw_diff, hL_diff, hp] with s hs_γ hs_w hs_L hs_p
    exact (coordinate_hasDerivAt_fst_of_hamiltonEquations hs_γ hs_w hs_L hs_p).deriv.symm
  have hH_diff : DifferentiableAt ℝ (TauCeti.legendreHamiltonian L w) (γ t) :=
    (TauCeti.hasFDerivAt_legendreHamiltonian hw_diff.self_of_nhds hL_diff.self_of_nhds
      hp.self_of_nhds).differentiableAt
  have hHam :
      HasDerivAt γ
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian L w) (γ t)) t :=
    (hasDerivAt_strongDualHamilton_iff_coordinate hH_diff).mpr hγ.self_of_nhds
  have hEL := TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField
    hHam hw_diff.self_of_nhds hL_diff.self_of_nhds hp
  have hq_deriv : deriv (fun r ↦ (γ r).1) t = w (γ t) := hEL.1.deriv
  intro i
  have hEL_i :
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ L ((γ s).1, v)) (w (γ s)) (EuclideanSpace.basisFun ι ℝ i))
        (fderiv ℝ (fun y ↦ L (y, w (γ t))) (γ t).1 (EuclideanSpace.basisFun ι ℝ i)) t :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun ι ℝ i)).hasFDerivAt.comp_hasDerivAt
      t hEL.2.2
  have hcongr :
      (fun s ↦ fderiv ℝ (fun v ↦ L ((γ s).1, v)) (deriv (fun r ↦ (γ r).1) s)
          (EuclideanSpace.basisFun ι ℝ i)) =ᶠ[𝓝 t]
        (fun s ↦ fderiv ℝ (fun v ↦ L ((γ s).1, v)) (w (γ s))
          (EuclideanSpace.basisFun ι ℝ i)) :=
    hwq.mono fun s hs ↦ by dsimp only; rw [hs]
  rw [hq_deriv]
  exact hEL_i.congr_of_eventuallyEq hcongr

/-- **Coordinate kinetic-minus-potential Hamiltonian equations**: for `L(q, v) = (m/2) ‖v‖² - U(q)`
(`m ≠ 0`), coordinate Hamilton's equations for `legendreHamiltonian L w` yield
`\dot q_i = p_i / m` and `\dot p_i = -∂_{q_i} U(q)`. -/
theorem coordinate_kineticMinusPotential_hamiltonEquations
    {m : ℝ} (hm : m ≠ 0) {U : EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι)} {t : ℝ}
    (hU : DifferentiableAt ℝ U (γ t).1)
    (hγ : ∀ i : ι,
      HasDerivAt (fun s ↦ (γ s).1 i)
        (fderiv ℝ
          (TauCeti.legendreHamiltonian (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1)
            (fun z ↦ m⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm z.2) ∘
            (euclideanPhaseCLE ι).symm)
          (euclideanPhaseCLE ι (γ t)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inr i))) t ∧
      HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.basisFun ι ℝ i))
        (-fderiv ℝ
          (TauCeti.legendreHamiltonian (fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1)
            (fun z ↦ m⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm z.2) ∘
            (euclideanPhaseCLE ι).symm)
          (euclideanPhaseCLE ι (γ t)) (EuclideanSpace.basisFun (ι ⊕ ι) ℝ (Sum.inl i))) t) :
    ∀ i : ι,
      HasDerivAt (fun s ↦ (γ s).1 i) (m⁻¹ * (γ t).2 (EuclideanSpace.basisFun ι ℝ i)) t ∧
      HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.basisFun ι ℝ i))
        (-fderiv ℝ U (γ t).1 (EuclideanSpace.basisFun ι ℝ i)) t := by
  let L : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1
  let w : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
    fun z ↦ m⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm z.2
  have hw_diff : DifferentiableAt ℝ w (γ t) := by
    have hclm : w = fun z ↦
        m⁻¹ • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap z.2) :=
      rfl
    rw [hclm]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.differentiableAt.comp (γ t)
      differentiableAt_snd).const_smul m⁻¹
  have hL_diff : DifferentiableAt ℝ L ((γ t).1, w (γ t)) := by
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        m / 2 * ‖y.2‖ ^ 2) ((γ t).1, w (γ t)) := by
      have hsq : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2) (w (γ t)) := by
        have hi : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ ι ↦ ⟪v, v⟫_ℝ) (w (γ t)) :=
          DifferentiableAt.inner ℝ
            (differentiableAt_id : DifferentiableAt ℝ id (w (γ t)))
            (differentiableAt_id : DifferentiableAt ℝ id (w (γ t)))
        simpa only [real_inner_self_eq_norm_sq] using hi
      have hsnd_at :
          DifferentiableAt ℝ (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _)
            ((γ t).1, w (γ t)) :=
        differentiableAt_snd
      exact (hsq.comp ((γ t).1, w (γ t)) hsnd_at).const_mul (m / 2)
    have hfst_at :
        DifferentiableAt ℝ (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _)
          ((γ t).1, w (γ t)) :=
      differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ U y.1)
        ((γ t).1, w (γ t)) := hU.comp ((γ t).1, w (γ t)) hfst_at
    exact h1.sub h2
  have hp : fderiv ℝ (fun v ↦ L ((γ t).1, v)) (w (γ t)) = (γ t).2 := by
    have hleg := TauCeti.linearLegendreMap_kinetic_sub_potential_toDual_symm hm U (γ t)
    have hsnd := congrArg Prod.snd hleg
    rwa [TauCeti.linearLegendreMap_snd] at hsnd
  have hH_fderiv := TauCeti.hasFDerivAt_legendreHamiltonian hw_diff hL_diff hp
  have hHam :
      HasDerivAt γ
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian L w) (γ t)) t :=
    (hasDerivAt_strongDualHamilton_iff_coordinate hH_fderiv.differentiableAt).mpr hγ
  have hHV := TauCeti.hamiltonianVectorField_legendreHamiltonian hw_diff hL_diff hp
  have hfst : HasDerivAt (fun s ↦ (γ s).1) (w (γ t)) t := by
    have h1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι)
      (StrongDual ℝ (EuclideanSpace ℝ ι))).hasFDerivAt.comp_hasDerivAt t hHam
    rw [hHV] at h1
    exact h1
  have hsnd : HasDerivAt (fun s ↦ (γ s).2) (fderiv ℝ (fun y ↦ L (y, w (γ t))) (γ t).1) t := by
    have h2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι)
      (StrongDual ℝ (EuclideanSpace ℝ ι))).hasFDerivAt.comp_hasDerivAt t hHam
    rw [hHV] at h2
    exact h2
  have hfderivL :
      fderiv ℝ (fun y ↦ L (y, w (γ t))) (γ t).1 = -fderiv ℝ U (γ t).1 := by
    have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ ι ↦ m / 2 * ‖w (γ t)‖ ^ 2)
        (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) (γ t).1 :=
      hasFDerivAt_const _ _
    have hsub := hc.fun_sub hU.hasFDerivAt
    simpa only [L, zero_sub] using hsub.fderiv
  intro i
  constructor
  · have hq := ((coordCLM ι i).hasFDerivAt.comp_hasDerivAt t hfst)
    have hval : coordCLM ι i (w (γ t)) = m⁻¹ * (γ t).2 (EuclideanSpace.basisFun ι ℝ i) := by
      rw [coordCLM_apply]
      change (m⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (γ t).2) i = _
      rw [PiLp.smul_apply, smul_eq_mul, ← EuclideanSpace.basisFun_inner, real_inner_comm,
        InnerProductSpace.toDual_symm_apply]
    exact hval ▸ hq
  · have hp_i :
        HasDerivAt (fun s ↦ (γ s).2 (EuclideanSpace.basisFun ι ℝ i))
          ((fderiv ℝ (fun y ↦ L (y, w (γ t))) (γ t).1) (EuclideanSpace.basisFun ι ℝ i)) t :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun ι ℝ i)).hasFDerivAt.comp_hasDerivAt
        t hsnd
    simpa only [hfderivL, neg_apply] using hp_i

end CoordinateEulerLagrange

end EuclideanSpace
