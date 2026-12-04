module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Analysis.VonNeumannAlgebra.InjectivityPermanence
public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaConjugation

public import TauCeti.Analysis.InnerProductSpace.Amplification

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Commutant Invariance of Von Neumann Algebra Injectivity

This module establishes the general commutant invariance theorem for concrete von Neumann algebras
acting on an arbitrary complex Hilbert space: a concrete von Neumann algebra `M` is injective if
and only if its commutant `M.commutant` is injective.

## Main declarations

- `VonNeumannAlgebra.compSub`, `VonNeumannAlgebra.liftSub`, `VonNeumannAlgebra.cpConj`:
  subspace compression, zero-extension lifting, and completely positive conjugation maps.
- `VonNeumannAlgebra.reduceVNA`, `VonNeumannAlgebra.IsInjective.reduceVNA`: reduced von Neumann
  algebras $p M p$ on closed subspaces $K = p H$ and permanence of injectivity.
- `VonNeumannAlgebra.matrixOp`, `VonNeumannAlgebra.matrixVNA`, `VonNeumannAlgebra.diagVNA`,
  `VonNeumannAlgebra.diagVNAEquiv`, `VonNeumannAlgebra.IsInjective.matrixVNA`: finite matrix
  amplification $M_n(M)$ and diagonal amplification $M \otimes 1_n$, commutant duality
  $(M \otimes 1_n)' = M_n(M')$, and permanence of injectivity under matrix amplification.
- `VonNeumannAlgebra.commSpanClosure`, `VonNeumannAlgebra.compressionCommutantEquiv`,
  `VonNeumannAlgebra.compressionCommutantEquivOfTop`,
  `VonNeumannAlgebra.IsInjective.commutant_reduceVNA`: the compression commutant theorem
  $(p' M' p')' \cong z M z$ for $p' \in M'$, where $z \in Z(M)$ is the central cover projection
  of $p'$.
- `VonNeumannAlgebra.finCyclicSubspace`, `VonNeumannAlgebra.isInjective_reduceVNA_finCyclic`,
  `VonNeumannAlgebra.isInjective_commutant_of_isInjective`,
  `VonNeumannAlgebra.connes_injective_commutant_iff_proof`: proof of
  `M.IsInjective ↔ M.commutant.IsInjective` combining Tomita's modular conjugation, finite cyclic
  sum reductions, and WOT-limit permanence of injectivity.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology
open Filter Metric TauCeti

namespace VonNeumannAlgebra

section SubspaceOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Compression of an operator `T : H →L[ℂ] H` to a closed subspace `K`. -/
def compSub (K : Submodule ℂ H) [K.HasOrthogonalProjection] (T : H →L[ℂ] H) : K →L[ℂ] K :=
  K.orthogonalProjectionOnto.comp (T.comp K.subtypeL)

/-- Lifting an operator `S : K →L[ℂ] K` back to `H` by acting as `0` on `Kᗮ`. -/
def liftSub (K : Submodule ℂ H) [K.HasOrthogonalProjection] (S : K →L[ℂ] K) : H →L[ℂ] H :=
  K.subtypeL.comp (S.comp K.orthogonalProjectionOnto)

/-- Applying the compression `compSub K T` to `x : K` projects `T x` orthogonally onto `K`. -/
@[simp] theorem compSub_apply (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (x : K) :
    compSub K T x = K.orthogonalProjectionOnto (T x.1) := by rfl

/-- Applying the lifted operator `liftSub K S` to `x : H` projects `x` onto `K` and applies `S`. -/
@[simp] theorem liftSub_apply (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (S : K →L[ℂ] K) (x : H) :
    liftSub K S x = (S (K.orthogonalProjectionOnto x) : H) := by rfl

/-- Compressing the zero operator to `K` yields the zero operator on `K`. -/
@[simp] theorem compSub_zero (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    compSub K 0 = 0 := by ext x; simp

/-- Compressing a lifted operator `liftSub K S` back to `K` recovers `S`. -/
@[simp] theorem compSub_liftSub (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (S : K →L[ℂ] K) : compSub K (liftSub K S) = S := by
  ext x; simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Lifting the compression `compSub K T` equals the sandwich `P_K T P_K`. -/
theorem liftSub_compSub (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H) :
    liftSub K (compSub K T) = K.starProjection * T * K.starProjection := by
  ext x; rfl

/-- Lifting the identity operator on `K` gives the orthogonal projection `K.starProjection`. -/
@[simp] theorem liftSub_one (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    liftSub K 1 = K.starProjection := by
  ext x; rfl

/-- Lifting the zero operator on `K` yields the zero operator on `H`. -/
@[simp] theorem liftSub_zero (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    liftSub K 0 = 0 := by ext x; simp

/-- Lifting operators from `K` to `H` is additive. -/
@[simp] theorem liftSub_add (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (S₁ S₂ : K →L[ℂ] K) : liftSub K (S₁ + S₂) = liftSub K S₁ + liftSub K S₂ := by ext x; simp

/-- Lifting operators from `K` to `H` preserves scalar multiplication. -/
@[simp] theorem liftSub_smul (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (c : ℂ) (S : K →L[ℂ] K) : liftSub K (c • S) = c • liftSub K S := by ext x; simp

/-- Lifting operators from `K` to `H` preserves multiplication. -/
@[simp] theorem liftSub_mul (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (S₁ S₂ : K →L[ℂ] K) : liftSub K (S₁ * S₂) = liftSub K S₁ * liftSub K S₂ := by
  ext x
  exact congrArg (fun y ↦ (S₁ y : H))
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

/-- Compression to `K` is additive. -/
theorem compSub_add (K : Submodule ℂ H) [K.HasOrthogonalProjection] (T₁ T₂ : H →L[ℂ] H) :
    compSub K (T₁ + T₂) = compSub K T₁ + compSub K T₂ := by ext x; simp

/-- Compression to `K` preserves scalar multiplication. -/
theorem compSub_smul (K : Submodule ℂ H) [K.HasOrthogonalProjection] (c : ℂ) (T : H →L[ℂ] H) :
    compSub K (c • T) = c • compSub K T := by ext x; simp

/-- Compressing the identity operator on `H` to `K` yields the identity operator on `K`. -/
theorem compSub_one (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    compSub K 1 = 1 := by
  ext x; simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Compressing `K.starProjection` to `K` yields the identity operator on `K`. -/
theorem compSub_starProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    compSub K K.starProjection = 1 := by
  ext x
  change (K.orthogonalProjectionOnto (K.starProjection x.1) : H) = x.1
  rw [Submodule.starProjection_eq_self_iff.mpr x.2,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Zero-extension lifting `liftSub K` is injective. -/
theorem liftSub_injective (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    Function.Injective (liftSub K) :=
  Function.LeftInverse.injective (compSub_liftSub K)

/-- Compression to `K` is contractive in operator norm. -/
theorem norm_compSub_le (K : Submodule ℂ H) [K.HasOrthogonalProjection] (T : H →L[ℂ] H) :
    ‖compSub K T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  calc ‖compSub K T x‖ = ‖K.orthogonalProjectionOnto (T x.1)‖ := rfl
    _ ≤ ‖T x.1‖ := K.norm_orthogonalProjectionOnto_apply_le (T x.1)
    _ ≤ ‖T‖ * ‖x.1‖ := T.le_opNorm x.1
    _ = ‖T‖ * ‖x‖ := rfl

/-- Zero-extension lifting from `K` to `H` is contractive in operator norm. -/
theorem norm_liftSub_le (K : Submodule ℂ H) [K.HasOrthogonalProjection] (S : K →L[ℂ] K) :
    ‖liftSub K S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ ?_
  calc ‖liftSub K S x‖ = ‖S (K.orthogonalProjectionOnto x)‖ := rfl
    _ ≤ ‖S‖ * ‖K.orthogonalProjectionOnto x‖ := S.le_opNorm _
    _ ≤ ‖S‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg S)

/-- If `T` commutes with `K.starProjection`, then `compSub K T` agrees with the restriction of `T`
to `K`. -/
theorem compSub_apply_val_of_commute {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (hT : K.starProjection * T = T * K.starProjection) (x : K) :
    (compSub K T x : H) = T x.1 := by
  change (K.starProjection * T) x.1 = T x.1
  rw [hT, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr x.2]

/-- If `T₁` commutes with `K.starProjection`, then compression to `K` distributes over `T₁ * T₂`. -/
theorem compSub_mul_of_commute {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {T₁ T₂ : H →L[ℂ] H} (hT₁ : K.starProjection * T₁ = T₁ * K.starProjection) :
    compSub K (T₁ * T₂) = compSub K T₁ * compSub K T₂ := by
  apply liftSub_injective K
  rw [liftSub_mul, liftSub_compSub, liftSub_compSub, liftSub_compSub]
  have hp : K.starProjection * K.starProjection = K.starProjection :=
    (Submodule.isIdempotentElem_starProjection K).eq
  symm
  calc (K.starProjection * T₁ * K.starProjection) * (K.starProjection * T₂ * K.starProjection)
      = K.starProjection * T₁ * (K.starProjection * K.starProjection) * T₂ *
          K.starProjection := by simp only [mul_assoc]
    _ = K.starProjection * (T₁ * K.starProjection) * T₂ * K.starProjection := by
          rw [hp]; simp only [mul_assoc]
    _ = (K.starProjection * K.starProjection) * T₁ * T₂ * K.starProjection := by
          rw [← hT₁]; simp only [mul_assoc]
    _ = K.starProjection * (T₁ * T₂) * K.starProjection := by
          rw [hp]; simp only [mul_assoc]

private lemma mul_liftSub_eq (K : Submodule ℂ H) [K.HasOrthogonalProjection] (S : K →L[ℂ] K) :
    K.starProjection * liftSub K S = liftSub K S ∧
      liftSub K S * K.starProjection = liftSub K S :=
  ⟨Eq.trans (congrArg (· * _) (liftSub_one K).symm) (by rw [← liftSub_mul, one_mul]),
   Eq.trans (congrArg (_ * ·) (liftSub_one K).symm) (by rw [← liftSub_mul, mul_one])⟩

end SubspaceOps

section SubspaceReduction

variable {H K₁ K₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- Completely positive conjugation `T ↦ V† ∘ T ∘ V` induced by a bounded linear map `V`. -/
def cpConj (V : K₁ →L[ℂ] K₂) : (K₂ →L[ℂ] K₂) →CP (K₁ →L[ℂ] K₁) where
  toLinearMap :=
    { toFun := fun T ↦ V.adjoint.comp (T.comp V)
      map_add' := fun T S ↦ ContinuousLinearMap.ext fun x ↦ by simp
      map_smul' := fun c T ↦ ContinuousLinearMap.ext fun x ↦ by simp }
  map_cstarMatrix_nonneg' k M hM := by
    rw [PaperLib.CStarMatrix.clm_nonneg_iff] at hM ⊢
    intro v
    simp only [CStarMatrix.map_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have heq : (∑ i : Fin k, ∑ j : Fin k,
        ⟪v i, (V.adjoint.comp ((M i j).comp V)) (v j)⟫_ℂ) =
        ∑ i : Fin k, ∑ j : Fin k, ⟪V (v i), M i j (V (v j))⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    exact hM (fun i ↦ V (v i))

/-- Evaluation of `cpConj V` at an operator `T`. -/
@[simp] theorem cpConj_apply (V : K₁ →L[ℂ] K₂) (T : K₂ →L[ℂ] K₂) :
    cpConj V T = V.adjoint.comp (T.comp V) := by rfl

private def cpComp' {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) : A →CP C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h1 := f.map_cstarMatrix_nonneg M hM
    have h2 := g.map_cstarMatrix_nonneg (M.map f) h1
    convert h2 using 1
    ext i j
    rfl

private theorem cpComp'_apply {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) (a : A) : cpComp' g f a = g (f a) := rfl

/-- Compression `compSub K` coincides with completely positive conjugation by `K.subtypeL`. -/
theorem compSub_eq_cpConj (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
    (T : H →L[ℂ] H) : compSub K T = cpConj K.subtypeL T := by
  rw [cpConj_apply, Submodule.adjoint_subtypeL]; rfl

/-- Zero-extension lifting `liftSub K` coincides with completely positive conjugation by
`K.orthogonalProjectionOnto`. -/
theorem liftSub_eq_cpConj (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
    (S : K →L[ℂ] K) : liftSub K S = cpConj K.orthogonalProjectionOnto S := by
  rw [cpConj_apply, Submodule.adjoint_orthogonalProjectionOnto]; rfl

/-- Zero-extension lifting from `K` to `H` commutes with the adjoint. -/
@[simp] theorem liftSub_star (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
    (S : K →L[ℂ] K) : liftSub K (star S) = star (liftSub K S) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    liftSub, liftSub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto]; rfl

/-- Compression to `K` commutes with the adjoint. -/
@[simp] theorem compSub_star (K : Submodule ℂ H) [K.HasOrthogonalProjection] [CompleteSpace K]
    (T : H →L[ℂ] H) : compSub K (star T) = star (compSub K T) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    compSub, compSub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto]; rfl

/-- The **reduced von Neumann algebra** $p M p$ on a closed subspace `K` with
$p = P_K \in M$. -/
def reduceVNA (M : VonNeumannAlgebra H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    [CompleteSpace K] (hpM : K.starProjection ∈ M) : VonNeumannAlgebra K where
  toStarSubalgebra :=
    { carrier := {S | liftSub K S ∈ M}
      mul_mem' := fun h₁ h₂ ↦ by
        change liftSub K _ ∈ M; rw [liftSub_mul]; exact mul_mem h₁ h₂
      one_mem' := by change liftSub K 1 ∈ M; rw [liftSub_one]; exact hpM
      add_mem' := fun h₁ h₂ ↦ by
        change liftSub K _ ∈ M; rw [liftSub_add]; exact add_mem h₁ h₂
      zero_mem' := by change liftSub K 0 ∈ M; rw [liftSub_zero]; exact zero_mem M
      algebraMap_mem' := fun c ↦ by
        change liftSub K _ ∈ M
        rw [Algebra.algebraMap_eq_smul_one, liftSub_smul, liftSub_one]
        exact SMulMemClass.smul_mem c hpM
      star_mem' := fun hS ↦ by
        change liftSub K _ ∈ M; rw [liftSub_star]; exact star_mem hS }
  centralizer_centralizer' := by
    let C : Set (K →L[ℂ] K) := {S | liftSub K S ∈ M}
    refine Set.Subset.antisymm (fun S hS ↦ ?_) Set.subset_centralizer_centralizer
    change liftSub K S ∈ M
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro B hB
    have hBp := mem_commutant_iff.mp hB K.starProjection hpM
    have hcomp : compSub K B ∈ C.centralizer := fun A hA ↦ by
      ext x
      refine Eq.trans (congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          (A (K.orthogonalProjectionOnto (B x.1)))).symm) ?_
      change (K.orthogonalProjectionOnto ((liftSub K A * B) x.1) : H) = _
      rw [mem_commutant_iff.mp hB (liftSub K A) hA]
      exact congrArg (fun y ↦ (K.orthogonalProjectionOnto (B (A y : H)) : H))
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)
    have hlift := congrArg (liftSub K) (hS (compSub K B) hcomp)
    rw [liftSub_mul, liftSub_mul, liftSub_compSub] at hlift
    have hpS := mul_liftSub_eq K S
    rw [show K.starProjection * B * K.starProjection * liftSub K S = B * liftSub K S by
          rw [hBp, mul_assoc, mul_assoc, hpS.1, hpS.1],
        show liftSub K S * (K.starProjection * B * K.starProjection) = liftSub K S * B by
          rw [← mul_assoc, ← mul_assoc, hpS.2, mul_assoc, ← hBp, ← mul_assoc, hpS.2]] at hlift
    exact hlift

/-- Membership characterization for the reduced von Neumann algebra `reduceVNA M K hpM`. -/
@[simp] theorem mem_reduceVNA_iff {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] [CompleteSpace K] {hpM : K.starProjection ∈ M} {S : K →L[ℂ] K} :
    S ∈ reduceVNA M K hpM ↔ liftSub K S ∈ M := Iff.rfl

/-- Compressing any operator `T ∈ M` to `K` lands in the reduced von Neumann algebra
`reduceVNA M K hpM`. -/
theorem compSub_mem_reduceVNA {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] [CompleteSpace K] (hpM : K.starProjection ∈ M)
    {T : H →L[ℂ] H} (hT : T ∈ M) : compSub K T ∈ reduceVNA M K hpM := by
  rw [mem_reduceVNA_iff, liftSub_compSub]
  exact mul_mem (mul_mem hpM hT) hpM

/-- **Reduced-algebra permanence of injectivity:** if `M` is injective and `K.starProjection ∈ M`,
then `reduceVNA M K hpM` is injective. -/
theorem IsInjective.reduceVNA {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] [CompleteSpace K]
    (hpM : K.starProjection ∈ M) : (reduceVNA M K hpM).IsInjective := by
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  let E0 : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    cpComp' (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      M.toStarSubalgebra.subtype) E.toCompletelyPositiveMap
  let Φ : (K →L[ℂ] K) →CP (K →L[ℂ] K) :=
    cpComp' (cpConj K.subtypeL) (cpComp' E0 (cpConj K.orthogonalProjectionOnto))
  have hΦ_eq (S : K →L[ℂ] K) : Φ S = compSub K (E (liftSub K S)).1 := by
    simp only [Φ, E0, cpComp'_apply, ← compSub_eq_cpConj, ← liftSub_eq_cpConj]
    rfl
  refine PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection Φ (fun S ↦ ?_) (fun S hS ↦ ?_)
  · rw [hΦ_eq]
    exact compSub_mem_reduceVNA hpM (E (liftSub K S)).2
  · rw [hΦ_eq]
    have hEq : E (liftSub K S) = ⟨liftSub K S, hS⟩ := E.map_inclusion ⟨liftSub K S, hS⟩
    rw [hEq, compSub_liftSub]

end SubspaceReduction

section MatrixOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $n$-fold Hilbert space direct sum $H^{\oplus n}$. -/
abbrev Hn (H : Type*) (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ H)

/-- The operator on `Hn H n` defined by an $n \times n$ matrix of operators on `H`. -/
def matrixOp {n : ℕ} (A : Fin n → Fin n → H →L[ℂ] H) : Hn H n →L[ℂ] Hn H n :=
  ∑ i : Fin n, ∑ j : Fin n,
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ H) i) ∘L
      (A i j ∘L PiLp.proj 2 (fun _ : Fin n ↦ H) j)

/-- Entrywise evaluation of `matrixOp A` on a vector `v : Hn H n`. -/
@[simp] theorem matrixOp_apply {n : ℕ} (A : Fin n → Fin n → H →L[ℂ] H)
    (v : Hn H n) (i : Fin n) :
    matrixOp A v i = ∑ j : Fin n, A i j (v j) := by
  simp only [matrixOp, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, PiLp.proj_apply,
    ContinuousLinearEquiv.coe_coe]
  have hterm (r j : Fin n) :
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H)).symm
        (Pi.single (M := fun _ : Fin n ↦ H) r (A r j (v j)))).ofLp i =
        if i = r then A r j (v j) else 0 := by
    change Pi.single (M := fun _ : Fin n ↦ H) r (A r j (v j)) i = _
    simp [Pi.single_apply]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Finset.sum_ite_eq]

/-- Extracting the `(i, j)`-entry of `matrixOp A` recovers `A i j`. -/
@[simp] theorem piLpEntry_matrixOp {n : ℕ} (A : Fin n → Fin n → H →L[ℂ] H) (i j : Fin n) :
    (matrixOp A).piLpEntry i j = A i j := by
  ext x
  simp only [ContinuousLinearMap.piLpEntry_apply, matrixOp_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Reassembling an operator on `Hn H n` from its matrix entries `T.piLpEntry` recovers `T`. -/
theorem matrixOp_piLpEntry {n : ℕ} (T : Hn H n →L[ℂ] Hn H n) :
    matrixOp (fun i j ↦ T.piLpEntry i j) = T := by
  ext v i
  rw [matrixOp_apply, ← T.apply_eq_sum_piLpEntry v i]

/-- The matrix operator with all zero entries is `0`. -/
theorem matrixOp_zero {n : ℕ} : matrixOp (fun _ _ : Fin n ↦ (0 : H →L[ℂ] H)) = 0 := by
  ext v i; simp

/-- The matrix operator with identity entries on the diagonal and `0` elsewhere is `1`. -/
theorem matrixOp_one {n : ℕ} :
    matrixOp (fun i j : Fin n ↦ if i = j then (1 : H →L[ℂ] H) else 0) = 1 := by
  ext v i
  simp only [matrixOp_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- `matrixOp` sends entrywise sums of operator matrices to sums of operators. -/
theorem matrixOp_add {n : ℕ} (A B : Fin n → Fin n → H →L[ℂ] H) :
    matrixOp (fun i j ↦ A i j + B i j) = matrixOp A + matrixOp B := by
  ext v i; simp [Finset.sum_add_distrib]

/-- `matrixOp` sends entrywise scalar multiples of operator matrices to scalar multiples. -/
theorem matrixOp_smul {n : ℕ} (c : ℂ) (A : Fin n → Fin n → H →L[ℂ] H) :
    matrixOp (fun i j ↦ c • A i j) = c • matrixOp A := by
  ext v i; simp [Finset.smul_sum]

/-- `matrixOp` sends matrix products of operator matrices to operator composition. -/
theorem matrixOp_mul {n : ℕ} (A B : Fin n → Fin n → H →L[ℂ] H) :
    matrixOp (fun i j ↦ ∑ k : Fin n, A i k * B k j) = matrixOp A * matrixOp B := by
  ext v i
  simp only [matrixOp_apply, mul_apply_eq_comp, sum_apply, map_sum]
  rw [Finset.sum_comm]

end MatrixOps

section MatrixAmplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `matrixOp` sends the conjugate-transpose operator matrix to the adjoint operator. -/
theorem matrixOp_star {n : ℕ} (A : Fin n → Fin n → H →L[ℂ] H) :
    matrixOp (fun i j ↦ star (A j i)) = star (matrixOp A) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [PiLp.inner_apply, matrixOp_apply, inner_sum, sum_inner,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [Finset.sum_comm]

private lemma piLpEntry_comm_diag {n : ℕ} (T : Hn H n →L[ℂ] Hn H n) (a : H →L[ℂ] H) :
    T * PiLp.diagStarAlgHom ℂ H (Fin n) a = PiLp.diagStarAlgHom ℂ H (Fin n) a * T ↔
      ∀ i j : Fin n, T.piLpEntry i j * a = a * T.piLpEntry i j := by
  constructor
  · intro h i j
    ext x
    have h1 := congrArg (fun S : Hn H n →L[ℂ] Hn H n ↦ S (PiLp.single 2 j x) i) h
    simpa [mul_apply_eq_comp, PiLp.diagStarAlgHom_apply_single, PiLp.diagStarAlgHom_apply] using h1
  · intro h
    ext v i
    simp only [mul_apply_eq_comp, PiLp.diagStarAlgHom_apply, T.apply_eq_sum_piLpEntry, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun (h i j) (v j)

private lemma centralizer_diag_set (M : VonNeumannAlgebra H) (n : ℕ) :
    ({T : Hn H n →L[ℂ] Hn H n | ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a}).centralizer =
      {T : Hn H n →L[ℂ] Hn H n | ∀ i j : Fin n, T.piLpEntry i j ∈ M.commutant} := by
  ext T
  simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  constructor
  · intro h i j
    rw [mem_commutant_iff]
    intro a ha
    have hc := (h (PiLp.diagStarAlgHom ℂ H (Fin n) a) ⟨a, ha, rfl⟩).symm
    exact ((piLpEntry_comm_diag T a).mp hc i j).symm
  · rintro h _ ⟨a, ha, rfl⟩
    exact ((piLpEntry_comm_diag T a).mpr fun i j ↦
      (mem_commutant_iff.mp (h i j) a ha).symm).symm

private lemma centralizer_matrix_set (M : VonNeumannAlgebra H) (n : ℕ) :
    ({T : Hn H n →L[ℂ] Hn H n | ∀ i j : Fin n, T.piLpEntry i j ∈ M}).centralizer =
      {T : Hn H n →L[ℂ] Hn H n |
        ∃ a ∈ M.commutant, T = PiLp.diagStarAlgHom ℂ H (Fin n) a} := by
  ext T
  simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, M.commutant.zero_mem, Subsingleton.elim _ _⟩
    · let i0 : Fin n := ⟨0, hn⟩
      let E (p q : Fin n) : Hn H n →L[ℂ] Hn H n :=
        matrixOp (fun i j : Fin n ↦ if i = p ∧ j = q then (1 : H →L[ℂ] H) else 0)
      have hE_mem (p q : Fin n) : ∀ i j : Fin n, (E p q).piLpEntry i j ∈ M := by
        intro i j; simp only [E, piLpEntry_matrixOp]; split_ifs
        · exact M.one_mem
        · exact M.zero_mem
      have hcommE (p q i j : Fin n) (x : H) :
          (if i = p then T.piLpEntry q j x else 0) =
            if j = q then T.piLpEntry i p x else 0 := by
        have hc := h (E p q) (hE_mem p q)
        have h1 := congrArg (fun S : Hn H n →L[ℂ] Hn H n ↦ S (PiLp.single 2 j x) i) hc
        have hL : ((E p q) (T (PiLp.single 2 j x))) i =
            if i = p then T.piLpEntry q j x else 0 := by
          simp only [E, matrixOp_apply, ContinuousLinearMap.piLpEntry_apply]
          by_cases hip : i = p
          · simp only [hip, ↓reduceIte, true_and]
            rw [Finset.sum_eq_single q]
            · simp
            · intro r _ hrq; simp [hrq]
            · intro hq; exact (hq (Finset.mem_univ q)).elim
          · simp [hip]
        have hR : (T ((E p q) (PiLp.single 2 j x))) i =
            if j = q then T.piLpEntry i p x else 0 := by
          have hvec : (E p q) (PiLp.single 2 j x) =
              if j = q then PiLp.single 2 p x else 0 := by
            ext r
            simp only [E, matrixOp_apply, PiLp.single_apply]
            by_cases hjq : j = q
            · subst hjq
              rw [Finset.sum_eq_single j]
              · by_cases hrp : r = p <;> simp [hrp]
              · intro k _ hk; simp [hk]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
            · simp only [hjq, ↓reduceIte, PiLp.zero_apply]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              by_cases hkj : k = j
              · subst hkj; simp [hjq]
              · simp [hkj]
          rw [hvec]
          split_ifs <;> simp
        simp only [mul_apply_eq_comp] at h1
        rw [hL, hR] at h1
        exact h1
      let a : H →L[ℂ] H := T.piLpEntry i0 i0
      have hT_eq : T = PiLp.diagStarAlgHom ℂ H (Fin n) a := by
        rw [← matrixOp_piLpEntry T]
        ext v i
        simp only [matrixOp_apply, PiLp.diagStarAlgHom_apply]
        have hentry (j : Fin n) : T.piLpEntry i j = if i = j then a else 0 := by
          ext x
          by_cases hij : i = j
          · subst hij
            simpa [a] using (hcommE i i0 i i0 x).symm
          · have h0 := hcommE i i i j x
            simpa [hij, eq_comm] using h0
        simp_rw [hentry]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      refine ⟨a, ?_, hT_eq⟩
      rw [mem_commutant_iff]
      intro b hb
      have hdiag : ∀ i j : Fin n, (PiLp.diagStarAlgHom ℂ H (Fin n) b).piLpEntry i j ∈ M := by
        intro i j; rw [ContinuousLinearMap.piLpEntry_diagStarAlgHom]
        split_ifs; exacts [hb, M.zero_mem]
      have hc := h (PiLp.diagStarAlgHom ℂ H (Fin n) b) hdiag
      rw [hT_eq] at hc
      ext x
      have h1 := congrArg (fun S : Hn H n →L[ℂ] Hn H n ↦ S (PiLp.single 2 i0 x) i0) hc
      simpa [mul_apply_eq_comp, PiLp.diagStarAlgHom_apply_single, PiLp.diagStarAlgHom_apply] using
        h1
  · rintro ⟨a, ha, rfl⟩ S hS
    exact (piLpEntry_comm_diag S a).mpr fun i j ↦
      mem_commutant_iff.mp ha (S.piLpEntry i j) (hS i j)

/-- The $n \times n$ matrix von Neumann algebra $M_n(M)$ on `Hn H n`. -/
def matrixVNA (M : VonNeumannAlgebra H) (n : ℕ) : VonNeumannAlgebra (Hn H n) where
  toStarSubalgebra :=
    { carrier := {T | ∀ i j : Fin n, T.piLpEntry i j ∈ M}
      mul_mem' := fun {T S} hT hS i j ↦ by
        have hent : (T * S).piLpEntry i j = ∑ k : Fin n, T.piLpEntry i k * S.piLpEntry k j := by
          conv_lhs =>
            rw [← matrixOp_piLpEntry T, ← matrixOp_piLpEntry S, ← matrixOp_mul, piLpEntry_matrixOp]
        rw [hent]
        exact sum_mem fun k _ ↦ mul_mem (hT i k) (hS k j)
      one_mem' := fun i j ↦ by
        rw [← matrixOp_one, piLpEntry_matrixOp]
        split_ifs; exacts [M.one_mem, M.zero_mem]
      add_mem' := fun {T S} hT hS i j ↦ by
        have hent : (T + S).piLpEntry i j = T.piLpEntry i j + S.piLpEntry i j := by
          conv_lhs =>
            rw [← matrixOp_piLpEntry T, ← matrixOp_piLpEntry S, ← matrixOp_add, piLpEntry_matrixOp]
        rw [hent]
        exact add_mem (hT i j) (hS i j)
      zero_mem' := fun i j ↦ by
        rw [← matrixOp_zero, piLpEntry_matrixOp]; exact M.zero_mem
      algebraMap_mem' := fun c i j ↦ by
        rw [Algebra.algebraMap_eq_smul_one, ← matrixOp_one, ← matrixOp_smul, piLpEntry_matrixOp]
        split_ifs
        · simpa [Algebra.algebraMap_eq_smul_one] using M.algebraMap_mem c
        · simp
      star_mem' := fun {T} hT i j ↦ by
        have hent : (star T).piLpEntry i j = star (T.piLpEntry j i) := by
          conv_lhs => rw [← matrixOp_piLpEntry T, ← matrixOp_star, piLpEntry_matrixOp]
        rw [hent]
        exact star_mem (hT j i) }
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      {T : Hn H n →L[ℂ] Hn H n | ∀ i j : Fin n, T.piLpEntry i j ∈ M}) = _
    rw [centralizer_matrix_set M n, centralizer_diag_set M.commutant n, M.commutant_commutant]

/-- The diagonal amplification von Neumann algebra $M \otimes 1_n$ on `Hn H n`. -/
def diagVNA (M : VonNeumannAlgebra H) (n : ℕ) : VonNeumannAlgebra (Hn H n) where
  toStarSubalgebra :=
    { carrier := {T | ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, (map_mul _ a b).symm⟩
      one_mem' := ⟨1, M.one_mem, (map_one _).symm⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, (map_add _ a b).symm⟩
      zero_mem' := ⟨0, M.zero_mem, (map_zero _).symm⟩
      algebraMap_mem' := fun c ↦
        ⟨algebraMap ℂ (H →L[ℂ] H) c, M.algebraMap_mem c,
          ((PiLp.diagStarAlgHom ℂ H (Fin n)).commutes c).symm⟩
      star_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨star a, star_mem ha, (map_star _ a).symm⟩ }
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      {T : Hn H n →L[ℂ] Hn H n | ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a}) = _
    rw [centralizer_diag_set M n, centralizer_matrix_set M.commutant n, M.commutant_commutant]

/-- Membership characterization for the matrix von Neumann algebra `matrixVNA M n`. -/
@[grind =] theorem mem_matrixVNA_iff {M : VonNeumannAlgebra H} {n : ℕ}
    {T : Hn H n →L[ℂ] Hn H n} :
    T ∈ matrixVNA M n ↔ ∀ i j : Fin n, T.piLpEntry i j ∈ M := Iff.rfl

/-- Membership characterization for the diagonal amplification `diagVNA M n`. -/
@[grind =] theorem mem_diagVNA_iff {M : VonNeumannAlgebra H} {n : ℕ}
    {T : Hn H n →L[ℂ] Hn H n} :
    T ∈ diagVNA M n ↔ ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a := Iff.rfl

/-- The commutant of the diagonal amplification $M \otimes 1_n$ is the matrix algebra
$M_n(M')$. -/
theorem commutant_diagVNA (M : VonNeumannAlgebra H) (n : ℕ) :
    (diagVNA M n).commutant = matrixVNA M.commutant n := by
  rw [← SetLike.coe_set_eq, VonNeumannAlgebra.coe_commutant]
  exact centralizer_diag_set M n

/-- The commutant of the matrix algebra $M_n(M)$ is the diagonal amplification $M' \otimes 1_n$. -/
theorem commutant_matrixVNA (M : VonNeumannAlgebra H) (n : ℕ) :
    (matrixVNA M n).commutant = diagVNA M.commutant n := by
  rw [← SetLike.coe_set_eq, VonNeumannAlgebra.coe_commutant]
  exact centralizer_matrix_set M n

/-- Canonical `⋆`-isomorphism $M \simeq M \otimes 1_n$ for $n > 0$. -/
def diagVNAEquiv (M : VonNeumannAlgebra H) {n : ℕ} (hn : 0 < n) :
    M ≃⋆ₐ[ℂ] diagVNA M n where
  toFun a := ⟨PiLp.diagStarAlgHom ℂ H (Fin n) a.1, ⟨a.1, a.2, rfl⟩⟩
  invFun T := ⟨T.1.piLpEntry ⟨0, hn⟩ ⟨0, hn⟩, by
    obtain ⟨a, ha, hEq⟩ := T.2
    rw [hEq, ContinuousLinearMap.piLpEntry_diagStarAlgHom]
    simpa using ha⟩
  left_inv a := Subtype.ext <| by
    simp [ContinuousLinearMap.piLpEntry_diagStarAlgHom]
  right_inv T := Subtype.ext <| by
    obtain ⟨a, ha, hEq⟩ := T.2
    simp [hEq, ContinuousLinearMap.piLpEntry_diagStarAlgHom]
  map_mul' a b := Subtype.ext (map_mul (PiLp.diagStarAlgHom ℂ H (Fin n)) a.1 b.1)
  map_add' a b := Subtype.ext (map_add (PiLp.diagStarAlgHom ℂ H (Fin n)) a.1 b.1)
  map_smul' c a := Subtype.ext (map_smul (PiLp.diagStarAlgHom ℂ H (Fin n)) c a.1)
  map_star' a := Subtype.ext (map_star (PiLp.diagStarAlgHom ℂ H (Fin n)) a.1)

/-- **Matrix amplification permanence of injectivity:** if `M` is injective, then `matrixVNA M n`
is injective for every $n \in \mathbb{N}$. -/
theorem IsInjective.matrixVNA {M : VonNeumannAlgebra H} (hM : M.IsInjective) (n : ℕ) :
    (matrixVNA M n).IsInjective := by
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  let E0 : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    cpComp' (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      M.toStarSubalgebra.subtype) E.toCompletelyPositiveMap
  let Φlin : (Hn H n →L[ℂ] Hn H n) →ₗ[ℂ] (Hn H n →L[ℂ] Hn H n) :=
    { toFun := fun T ↦ matrixOp (fun i j ↦ E0 (T.piLpEntry i j))
      map_add' := fun T S ↦ by
        rw [← matrixOp_add]
        congr 1; ext i j x
        change E0 ((T + S).piLpEntry i j) x = (E0 (T.piLpEntry i j) + E0 (S.piLpEntry i j)) x
        have hadd : (T + S).piLpEntry i j = T.piLpEntry i j + S.piLpEntry i j := by
          ext y; simp
        rw [hadd, map_add]
      map_smul' := fun c T ↦ by
        rw [RingHom.id_apply, ← matrixOp_smul]
        congr 1; ext i j x
        have hsm : (c • T).piLpEntry i j = c • T.piLpEntry i j := by
          ext y; simp
        change E0 ((c • T).piLpEntry i j) x = (c • E0 (T.piLpEntry i j)) x
        rw [hsm, map_smul] }
  let Φ : (Hn H n →L[ℂ] Hn H n) →CP (Hn H n →L[ℂ] Hn H n) :=
    { toLinearMap := Φlin
      map_cstarMatrix_nonneg' := fun k Y hY ↦ by
        rw [PaperLib.CStarMatrix.clm_nonneg_iff] at hY ⊢
        intro v
        let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
        let Z : CStarMatrix (Fin (k * n)) (Fin (k * n)) (H →L[ℂ] H) :=
          CStarMatrix.ofMatrix fun r s ↦ (Y (e r).1 (e s).1).piLpEntry (e r).2 (e s).2
        have hZ_apply (r s : Fin (k * n)) :
            Z r s = (Y (e r).1 (e s).1).piLpEntry (e r).2 (e s).2 := rfl
        have hZ : 0 ≤ Z := by
          rw [PaperLib.CStarMatrix.clm_nonneg_iff]
          intro w
          let u : Fin k → Hn H n := fun p ↦ WithLp.toLp 2 (fun i ↦ w (e.symm (p, i)))
          have heq : (∑ r : Fin (k * n), ∑ s : Fin (k * n), ⟪w r, Z r s (w s)⟫_ℂ) =
              ∑ p : Fin k, ∑ q : Fin k, ⟪u p, Y p q (u q)⟫_ℂ := by
            rw [← e.symm.sum_comp]
            simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [PiLp.inner_apply, (Y p q).apply_eq_sum_piLpEntry, inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [hZ_apply, u, ContinuousLinearMap.piLpEntry_apply]
          rw [heq]
          exact hY u
        have hEZ : 0 ≤ Z.map E0 := E0.map_cstarMatrix_nonneg Z hZ
        have hval := (PaperLib.CStarMatrix.clm_nonneg_iff.mp hEZ) (fun r ↦ v (e r).1 (e r).2)
        have heq2 : (∑ r : Fin (k * n), ∑ s : Fin (k * n),
            ⟪v (e r).1 (e r).2, (Z.map E0) r s (v (e s).1 (e s).2)⟫_ℂ) =
            ∑ p : Fin k, ∑ q : Fin k, ⟪v p, Φlin (Y p q) (v q)⟫_ℂ := by
          rw [← e.symm.sum_comp]
          simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [PiLp.inner_apply, Φlin, LinearMap.coe_mk, AddHom.coe_mk, matrixOp_apply,
            inner_sum, CStarMatrix.map_apply, hZ_apply, e.apply_symm_apply]
        rwa [heq2] at hval }
  refine PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection Φ
    (fun T i j ↦ ?_) (fun T hT ↦ ?_)
  · change (matrixOp (fun r s ↦ E0 (T.piLpEntry r s))).piLpEntry i j ∈ M
    rw [piLpEntry_matrixOp]
    exact (E (T.piLpEntry i j)).2
  · change matrixOp (fun r s ↦ E0 (T.piLpEntry r s)) = T
    conv_rhs => rw [← matrixOp_piLpEntry T]
    congr 1; funext i j
    exact congrArg Subtype.val (E.map_inclusion ⟨T.piLpEntry i j, hT i j⟩)

end MatrixAmplification

section CompressionCommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evaluation map from finitely supported `M'`-indexed families in `K` into `H`. -/
def commEval (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    (M.commutant →₀ K) →ₗ[ℂ] H :=
  Finsupp.lsum ℂ fun b' : M.commutant ↦ b'.1.toLinearMap.comp K.subtype

/-- Evaluation of `commEval M K` on a single generator `Finsupp.single b' k`. -/
theorem commEval_single (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    (b' : M.commutant) (k : K) :
    commEval M K (Finsupp.single b' k) = b'.1 k.1 := by
  simp [commEval]

/-- The central support subspace $\overline{\mathrm{span}(M' K)}$ of a subspace `K`. -/
def commSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) : Submodule ℂ H :=
  (LinearMap.range (commEval M K)).topologicalClosure

/-- The central support subspace `commSpanClosure M K` is norm-closed in `H`. -/
theorem isClosed_commSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    IsClosed (commSpanClosure M K : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of the closed central support subspace `commSpanClosure M K`. -/
instance instCompleteSpaceCommSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    CompleteSpace (commSpanClosure M K) :=
  (isClosed_commSpanClosure M K).completeSpace_coe

/-- Existence of the orthogonal projection onto `commSpanClosure M K`. -/
instance instHasOrthogonalProjectionCommSpanClosure (M : VonNeumannAlgebra H)
    (K : Submodule ℂ H) : (commSpanClosure M K).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (commSpanClosure M K)

/-- Every subspace `K` is contained in its central support subspace `commSpanClosure M K`. -/
theorem le_commSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    K ≤ commSpanClosure M K := by
  intro k hk
  refine Submodule.le_topologicalClosure _ ⟨Finsupp.single ⟨1, M.commutant.one_mem⟩ ⟨k, hk⟩, ?_⟩
  simp [commEval_single]

private lemma starProjection_comm_of_invariant {U : Submodule ℂ H} [U.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (hT : ∀ x ∈ U, T x ∈ U) (hTs : ∀ x ∈ U, star T x ∈ U) :
    T * U.starProjection = U.starProjection * T := by
  have hPTP : U.starProjection * T * U.starProjection = T * U.starProjection := by
    ext x
    change U.starProjection (T (U.starProjection x)) = T (U.starProjection x)
    exact Submodule.starProjection_eq_self_iff.mpr (hT _ (Submodule.starProjection_apply_mem U x))
  have hPsTP : U.starProjection * star T * U.starProjection = star T * U.starProjection := by
    ext x
    change U.starProjection (star T (U.starProjection x)) = star T (U.starProjection x)
    exact Submodule.starProjection_eq_self_iff.mpr (hTs _ (Submodule.starProjection_apply_mem U x))
  have hPT : U.starProjection * T = U.starProjection * T * U.starProjection := by
    have h := congrArg star hPsTP
    simp only [star_mul, star_star, (isSelfAdjoint_starProjection U).star_eq, mul_assoc] at h
    simpa [mul_assoc] using h.symm
  exact hPTP.symm.trans hPT.symm

/-- If `K.starProjection ∈ M.commutant`, then the orthogonal projection onto
`commSpanClosure M K` lies in the center $M \cap M'$. -/
theorem commSpanClosure_starProjection_mem (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (hpM' : K.starProjection ∈ M.commutant) :
    (commSpanClosure M K).starProjection ∈ M ∧
      (commSpanClosure M K).starProjection ∈ M.commutant := by
  have hinv_comm (c' : H →L[ℂ] H) (hc' : c' ∈ M.commutant) :
      ∀ y ∈ commSpanClosure M K, c' y ∈ commSpanClosure M K := by
    have hle : commSpanClosure M K ≤ (commSpanClosure M K).comap c'.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_commSpanClosure M K).preimage c'.continuous)
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      have hmap : c' (commEval M K x) =
          commEval M K (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ k) := by
        rw [Finsupp.sum, map_sum]
        simp only [commEval_single]
        simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
          mul_apply_eq_comp]
      rw [hmap]
      exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    exact fun y hy ↦ hle hy
  have hinv_M (a : H →L[ℂ] H) (ha : a ∈ M) :
      ∀ y ∈ commSpanClosure M K, a y ∈ commSpanClosure M K := by
    have haK : ∀ k : K, a k.1 ∈ K := fun k ↦ by
      have hcomm := mem_commutant_iff.mp hpM' a ha
      have h1 : K.starProjection (a k.1) = a k.1 := by
        calc K.starProjection (a k.1) = (K.starProjection * a) k.1 := rfl
          _ = (a * K.starProjection) k.1 := by rw [← hcomm]
          _ = a (K.starProjection k.1) := rfl
          _ = a k.1 := by rw [Submodule.starProjection_eq_self_iff.mpr k.2]
      exact Submodule.starProjection_eq_self_iff.mp h1
    have hle : commSpanClosure M K ≤ (commSpanClosure M K).comap a.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_commSpanClosure M K).preimage a.continuous)
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      have hmap : a (commEval M K x) =
          commEval M K (x.sum fun b' k ↦ Finsupp.single b' ⟨a k.1, haK k⟩) := by
        rw [Finsupp.sum, map_sum]
        simp only [commEval_single]
        simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        simpa [mul_apply_eq_comp] using
          DFunLike.congr_fun (mem_commutant_iff.mp b'.2 a ha) (x b').1
      rw [hmap]
      exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    exact fun y hy ↦ hle hy
  refine ⟨?_, ?_⟩
  · have hmem : (commSpanClosure M K).starProjection ∈ M.commutant.commutant := by
      rw [mem_commutant_iff]
      intro c' hc'
      exact starProjection_comm_of_invariant (hinv_comm c' hc') (hinv_comm (star c') (star_mem hc'))
    rwa [M.commutant_commutant] at hmem
  · rw [mem_commutant_iff]
    intro a ha
    exact starProjection_comm_of_invariant (hinv_M a ha) (hinv_M (star a) (star_mem ha))

private lemma compression_norm_bound {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    {T : K →L[ℂ] K} (hT : T ∈ (reduceVNA M.commutant K hpM').commutant)
    {n : ℕ} (b' : Fin n → H →L[ℂ] H) (hb' : ∀ i, b' i ∈ M.commutant) (k : Fin n → K) :
    ‖∑ i : Fin n, b' i (T (k i)).1‖ ≤ ‖T‖ * ‖∑ i : Fin n, b' i (k i).1‖ := by
  let N := reduceVNA M.commutant K hpM'
  let S : Hn K n →L[ℂ] Hn K n := matrixOp (fun i j ↦ compSub K (star (b' i) * b' j))
  have hS_mem : S ∈ matrixVNA N n := fun i j ↦ by
    rw [piLpEntry_matrixOp]
    exact compSub_mem_reduceVNA hpM' (mul_mem (star_mem (hb' i)) (hb' j))
  have hS_inner (v : Hn K n) :
      ⟪v, S v⟫_ℂ = ⟪∑ i : Fin n, b' i (v i).1, ∑ j : Fin n, b' j (v j).1⟫_ℂ := by
    rw [sum_inner]
    simp only [PiLp.inner_apply, S, matrixOp_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪(v i).1, (K.starProjection ((star (b' i) * b' j) (v j).1))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left,
      (isSelfAdjoint_starProjection K).adjoint_eq,
      Submodule.starProjection_eq_self_iff.mpr (v i).2,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, ← matrixOp_star]
    congr 1; funext i j
    rw [← compSub_star, star_mul, star_star]
  have hS_nonneg : 0 ≤ S := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨hS_sa, fun v ↦ ?_⟩
    have hsym : ⟪S v, v⟫_ℂ = ⟪v, S v⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS_sa v v
    rw [hsym, hS_inner v, Complex.nonneg_iff]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), by simpa using (inner_self_im (𝕜 := ℂ) _).symm⟩
  let A : Hn K n →L[ℂ] Hn K n := cfc Real.sqrt S
  have hA_mem : A ∈ matrixVNA N n := VonNeumannAlgebra.cfc_mem Real.sqrt hS_mem
  have hA_sa : IsSelfAdjoint A := cfc_predicate Real.sqrt S
  have hA_sq : A * A = S := by
    have hcont : ContinuousOn Real.sqrt (spectrum ℝ S) := Real.continuous_sqrt.continuousOn
    rw [← cfc_mul Real.sqrt Real.sqrt S hcont hcont]
    have heq : cfc (fun r : ℝ ↦ Real.sqrt r * Real.sqrt r) S = cfc (fun r : ℝ ↦ r) S :=
      cfc_congr fun r hr ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hS_nonneg hr)
    rw [heq, cfc_id' ℝ S]
  let D : Hn K n →L[ℂ] Hn K n := PiLp.diagStarAlgHom ℂ K (Fin n) T
  have hD_comm : D * A = A * D := by
    have hD_mem : D ∈ (matrixVNA N n).commutant := by
      rw [commutant_matrixVNA]; exact ⟨T, hT, rfl⟩
    exact (mem_commutant_iff.mp hD_mem A hA_mem).symm
  have hD_norm (w : Hn K n) : ‖D w‖ ≤ ‖T‖ * ‖w‖ := by
    have hsq : ‖D w‖ ^ 2 ≤ (‖T‖ * ‖w‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖T (w i)‖ ≤ ‖T‖ * ‖w i‖ := T.le_opNorm (w i)
      have h2 : ‖(D w) i‖ = ‖T (w i)‖ := by simp [D, PiLp.diagStarAlgHom_apply]
      rw [h2]
      nlinarith [norm_nonneg (T (w i)), norm_nonneg T, norm_nonneg (w i)]
    nlinarith [norm_nonneg (D w), mul_nonneg (norm_nonneg T) (norm_nonneg w)]
  let kv : Hn K n := WithLp.toLp 2 k
  have hsq_lhs : ‖∑ i : Fin n, b' i (T (k i)).1‖ ^ 2 = ‖A (D kv)‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, hA_sa.adjoint_eq,
      ← mul_apply_eq_comp, hA_sq, hS_inner (D kv)]
    simp [D, kv, PiLp.diagStarAlgHom_apply]
  have hsq_rhs : ‖∑ i : Fin n, b' i (k i).1‖ ^ 2 = ‖A kv‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, hA_sa.adjoint_eq,
      ← mul_apply_eq_comp, hA_sq, hS_inner kv]
  have hsq : ‖∑ i : Fin n, b' i (T (k i)).1‖ ^ 2 ≤
      (‖T‖ * ‖∑ i : Fin n, b' i (k i).1‖) ^ 2 := by
    rw [hsq_lhs, mul_pow, hsq_rhs]
    have hAD : A (D kv) = D (A kv) := by
      simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hD_comm kv).symm
    rw [hAD]
    have hnd := hD_norm (A kv)
    nlinarith [norm_nonneg (D (A kv)), norm_nonneg T, norm_nonneg (A kv)]
  nlinarith [norm_nonneg (∑ i : Fin n, b' i (T (k i)).1),
    mul_nonneg (norm_nonneg T) (norm_nonneg (∑ i : Fin n, b' i (k i).1))]

/-- **Compression commutant theorem:** for a closed subspace `K` with $p' = P_K \in M'$ and
central support $L = \overline{\mathrm{span}(M' K)}$ ($z = P_L \in Z(M)$), compression
$a \mapsto P_K a P_K$ gives a `⋆`-isomorphism $z M z \simeq (p' M' p')'$. -/
def compressionCommutantEquiv (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant) :
    reduceVNA M (commSpanClosure M K) (commSpanClosure_starProjection_mem M K hpM').1 ≃⋆ₐ[ℂ]
      (reduceVNA M.commutant K hpM').commutant := by
  let L := commSpanClosure M K
  let hzM : L.starProjection ∈ M := (commSpanClosure_starProjection_mem M K hpM').1
  let N := reduceVNA M.commutant K hpM'
  have hcomp_mem (a : H →L[ℂ] H) (ha : a ∈ M) : compSub K a ∈ N.commutant := by
    rw [mem_commutant_iff]
    intro B hB
    have hpK_comm : K.starProjection * a = a * K.starProjection :=
      (mem_commutant_iff.mp hpM' a ha).symm
    apply liftSub_injective K
    rw [liftSub_mul, liftSub_mul, liftSub_compSub]
    have hB_comm : liftSub K B * a = a * liftSub K B := (mem_commutant_iff.mp hB a ha).symm
    have hpB := mul_liftSub_eq K B
    calc liftSub K B * (K.starProjection * a * K.starProjection)
        = (liftSub K B * K.starProjection) * a * K.starProjection := by simp only [mul_assoc]
      _ = liftSub K B * a * K.starProjection := by rw [hpB.2]
      _ = a * liftSub K B * K.starProjection := by rw [hB_comm]
      _ = a * (K.starProjection * liftSub K B) := by rw [mul_assoc, hpB.2, hpB.1]
      _ = (a * K.starProjection) * liftSub K B := by simp only [mul_assoc]
      _ = (K.starProjection * a) * liftSub K B := by rw [hpK_comm]
      _ = K.starProjection * a * (K.starProjection * liftSub K B) := by rw [hpB.1]
      _ = (K.starProjection * a * K.starProjection) * liftSub K B := by simp only [mul_assoc]
  let φ : reduceVNA M L hzM →⋆ₐ[ℂ] N.commutant :=
    { toFun := fun S ↦ ⟨compSub K (liftSub L S.1), hcomp_mem _ S.2⟩
      map_one' := Subtype.ext <| by
        change compSub K (liftSub L 1) = 1
        rw [liftSub_one]
        ext k
        change (K.orthogonalProjectionOnto (L.starProjection k.1) : H) = k.1
        rw [Submodule.starProjection_eq_self_iff.mpr (le_commSpanClosure M K k.2),
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      map_mul' := fun S₁ S₂ ↦ Subtype.ext <| by
        change compSub K (liftSub L (S₁.1 * S₂.1)) =
          compSub K (liftSub L S₁.1) * compSub K (liftSub L S₂.1)
        rw [liftSub_mul]
        exact compSub_mul_of_commute (mem_commutant_iff.mp hpM' (liftSub L S₁.1) S₁.2).symm
      map_zero' := Subtype.ext <| by
        change compSub K (liftSub L 0) = 0; rw [liftSub_zero]; ext k; simp
      map_add' := fun S₁ S₂ ↦ Subtype.ext <| by
        change compSub K (liftSub L (S₁.1 + S₂.1)) =
          compSub K (liftSub L S₁.1) + compSub K (liftSub L S₂.1)
        rw [liftSub_add, compSub_add]
      commutes' := fun c ↦ Subtype.ext <| by
        change compSub K (liftSub L (algebraMap ℂ (L →L[ℂ] L) c)) = algebraMap ℂ (K →L[ℂ] K) c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, liftSub_smul,
          liftSub_one, compSub_smul]
        ext k
        change c • (K.orthogonalProjectionOnto (L.starProjection k.1) : H) = c • k.1
        rw [Submodule.starProjection_eq_self_iff.mpr (le_commSpanClosure M K k.2),
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      map_star' := fun S ↦ Subtype.ext <| by
        change compSub K (liftSub L (star S.1)) = star (compSub K (liftSub L S.1))
        rw [liftSub_star, compSub_star] }
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ hEq
    have hdiff : compSub K (liftSub L (S₁.1 - S₂.1)) = 0 := by
      have h1 : compSub K (liftSub L S₁.1) = compSub K (liftSub L S₂.1) :=
        congrArg Subtype.val hEq
      have hsub : liftSub L (S₁.1 - S₂.1) = liftSub L S₁.1 - liftSub L S₂.1 := by
        rw [sub_eq_add_neg, liftSub_add, show -S₂.1 = (-1 : ℂ) • S₂.1 by simp,
          liftSub_smul, neg_one_smul, ← sub_eq_add_neg]
      rw [hsub, sub_eq_add_neg, compSub_add, show -liftSub L S₂.1 = (-1 : ℂ) • liftSub L S₂.1
        by simp, compSub_smul, neg_one_smul, h1, add_neg_cancel]
    let a : H →L[ℂ] H := liftSub L (S₁.1 - S₂.1)
    have haM : a ∈ M := sub_mem S₁.2 S₂.2
    have haK (k : K) : a k.1 = 0 := by
      have h1 := compSub_apply_val_of_commute (mem_commutant_iff.mp hpM' a haM).symm k
      have h2 : (compSub K a k : H) = 0 := by
        change (compSub K (liftSub L (S₁.1 - S₂.1)) k : H) = 0
        rw [hdiff]; rfl
      exact h1.symm.trans h2
    have hker : L ≤ LinearMap.ker (a : H →ₗ[ℂ] H) := by
      refine Submodule.topologicalClosure_minimal _ ?_ a.isClosed_ker
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      change a (commEval M K x) = 0
      simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp b'.2 a haM) (x b').1
      simpa [mul_apply_eq_comp, haK (x b')] using hcomm
    apply Subtype.ext
    rw [← sub_eq_zero]
    ext y
    have hy0 : a y.1 = 0 := hker y.2
    have hya : a y.1 = ((S₁.1 - S₂.1) y : H) := by
      simp [a, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact hya.symm.trans hy0
  have hφ_surj : Function.Surjective φ := by
    intro ⟨T, hT⟩
    let e : (M.commutant →₀ K) →ₗ[ℂ] L :=
      (commEval M K).codRestrict L fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    have he_dense : DenseRange e := by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      intro y
      have hy : y.1 ∈ closure (LinearMap.range (commEval M K) : Set H) := by
        have hmem : y.1 ∈ ((LinearMap.range (commEval M K)).topologicalClosure : Set H) := y.2
        rwa [Submodule.topologicalClosure_coe] at hmem
      rw [Metric.mem_closure_iff] at hy ⊢
      intro ε hε
      obtain ⟨w, ⟨x, rfl⟩, hdist⟩ := hy ε hε
      exact ⟨e x, ⟨x, rfl⟩, hdist⟩
    let f : (M.commutant →₀ K) →ₗ[ℂ] L :=
      e.comp (Finsupp.mapRange.linearMap T.toLinearMap)
    have hbound (x : M.commutant →₀ K) : ‖f x‖ ≤ ‖T‖ * ‖e x‖ := by
      let s := x.support
      let eqv : Fin s.card ≃ s := s.equivFin.symm
      have hf_eq : (f x : H) = ∑ i : Fin s.card, (eqv i).1.1 (T (x (eqv i).1)).1 := by
        change commEval M K (x.mapRange T (map_zero T)) = _
        simp only [commEval, Finsupp.lsum_apply]
        rw [Finsupp.sum_mapRange_index (by intro _; simp), Finsupp.sum]
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
        rw [← Finset.sum_coe_sort s fun b' ↦ b'.1 (T (x b')).1, ← eqv.sum_comp]
      have he_eq : (e x : H) = ∑ i : Fin s.card, (eqv i).1.1 (x (eqv i).1).1 := by
        change commEval M K x = _
        simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
        rw [← Finset.sum_coe_sort s fun b' ↦ b'.1 (x b').1, ← eqv.sum_comp]
      change ‖(f x : H)‖ ≤ ‖T‖ * ‖(e x : H)‖
      rw [hf_eq, he_eq]
      exact compression_norm_bound hpM' hT (fun i ↦ (eqv i).1.1) (fun i ↦ (eqv i).1.2)
        (fun i ↦ x (eqv i).1)
    let aL : L →L[ℂ] L := f.extendOfNorm e
    have haL_e (x : M.commutant →₀ K) : aL (e x) = f x :=
      LinearMap.extendOfNorm_eq he_dense ⟨‖T‖, hbound⟩ x
    let a : H →L[ℂ] H := liftSub L aL
    have ha_mem : a ∈ M := by
      rw [← M.commutant_commutant, mem_commutant_iff]
      intro c' hc'
      have hcL_comm : L.starProjection * c' = c' * L.starProjection :=
        mem_commutant_iff.mp hc' L.starProjection hzM
      have hcL_on_L (y : L) : a (c' y.1) = c' (a y.1) := by
        have hclosed : IsClosed {y : L | a (c' y.1) = c' (a y.1)} :=
          isClosed_eq (a.continuous.comp (c'.continuous.comp continuous_subtype_val))
            (c'.continuous.comp (a.continuous.comp continuous_subtype_val))
        have hsub : Set.range e ⊆ {y : L | a (c' y.1) = c' (a y.1)} := by
          rintro _ ⟨x, rfl⟩
          have ha_ex (z : M.commutant →₀ K) : a (e z).1 = (f z).1 := by
            simp only [a, liftSub_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
              haL_e z]
          have hce : c' (e x).1 =
              (e (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ k)).1 := by
            change c' (commEval M K x) =
              commEval M K (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ k)
            rw [Finsupp.sum, map_sum]
            simp only [commEval_single]
            simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
              LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
              mul_apply_eq_comp]
          have hcf : c' (f x).1 =
              (f (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ k)).1 := by
            have hsum : f (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ k) =
                ∑ b' ∈ x.support, f (Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ (x b')) := by
              rw [Finsupp.sum, map_sum]
            change c' (f x).1 =
              L.subtype (f (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ k))
            rw [hsum, map_sum]
            change c' (commEval M K (x.mapRange T (map_zero T))) =
              ∑ b' ∈ x.support, commEval M K
                ((Finsupp.single ⟨c' * b'.1, mul_mem hc' b'.2⟩ (x b')).mapRange T (map_zero T))
            simp only [Finsupp.mapRange_single, commEval_single]
            simp only [commEval, Finsupp.lsum_apply]
            rw [Finsupp.sum_mapRange_index (by intro _; simp), Finsupp.sum, map_sum]
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            simp [mul_apply_eq_comp]
          change a (c' (e x).1) = c' (a (e x).1)
          rw [hce, ha_ex, ← hcf, ← ha_ex]
        exact closure_minimal hsub hclosed (he_dense y)
      ext v
      have hv_decomp : v = L.starProjection v + (v - L.starProjection v) := by abel
      have h1 : a (c' (L.starProjection v)) = c' (a (L.starProjection v)) :=
        hcL_on_L ⟨L.starProjection v, Submodule.starProjection_apply_mem L v⟩
      have h2 : a (c' (v - L.starProjection v)) = 0 := by
        have hP0 : L.starProjection (c' (v - L.starProjection v)) = 0 := by
          calc L.starProjection (c' (v - L.starProjection v))
              = (L.starProjection * c') (v - L.starProjection v) := rfl
            _ = c' (L.starProjection (v - L.starProjection v)) := by rw [hcL_comm]; rfl
            _ = c' (L.starProjection v - (L.starProjection * L.starProjection) v) := by
                rw [map_sub]; rfl
            _ = 0 := by
                rw [(Submodule.isIdempotentElem_starProjection L).eq, sub_self, map_zero]
        have horth : L.orthogonalProjectionOnto (c' (v - L.starProjection v)) = 0 :=
          Subtype.ext hP0
        simp only [a, liftSub_apply, horth, map_zero, ZeroMemClass.coe_zero]
      have h3 : a (v - L.starProjection v) = 0 := by
        have hP0 : L.starProjection (v - L.starProjection v) = 0 := by
          rw [map_sub]
          have := DFunLike.congr_fun (Submodule.isIdempotentElem_starProjection L).eq v
          simpa [mul_apply_eq_comp] using sub_eq_zero.mpr this.symm
        have horth : L.orthogonalProjectionOnto (v - L.starProjection v) = 0 :=
          Subtype.ext hP0
        simp only [a, liftSub_apply, horth, map_zero, ZeroMemClass.coe_zero]
      calc (c' * a) v = c' (a (L.starProjection v + (v - L.starProjection v))) := by
            rw [← hv_decomp]; rfl
        _ = c' (a (L.starProjection v)) := by rw [map_add, h3, add_zero]
        _ = a (c' (L.starProjection v)) := h1.symm
        _ = a (c' (L.starProjection v + (v - L.starProjection v))) := by
            rw [map_add, map_add, h2, add_zero]
        _ = (a * c') v := by rw [← hv_decomp]; rfl
    refine ⟨⟨aL, ha_mem⟩, Subtype.ext ?_⟩
    change compSub K a = T
    ext k
    have hk_eq : (e (Finsupp.single ⟨1, M.commutant.one_mem⟩ k) : H) = k.1 := by
      change commEval M K (Finsupp.single ⟨1, M.commutant.one_mem⟩ k) = k.1
      simp [commEval_single]
    have ha_k : a k.1 = (T k).1 := by
      have h1 : a (e (Finsupp.single ⟨1, M.commutant.one_mem⟩ k)).1 =
          (f (Finsupp.single ⟨1, M.commutant.one_mem⟩ k)).1 := by
        simp only [a, liftSub_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, haL_e]
      rw [hk_eq] at h1
      rw [h1]
      change commEval M K ((Finsupp.single ⟨1, M.commutant.one_mem⟩ k).mapRange T (map_zero T)) = _
      rw [Finsupp.mapRange_single, commEval_single]
      simp
    change (K.orthogonalProjectionOnto (a k.1) : H) = (T k).1
    rw [ha_k, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact StarAlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Explicit compression formula for `compressionCommutantEquiv M K hpM'`. -/
theorem compressionCommutantEquiv_apply (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    (S : reduceVNA M (commSpanClosure M K) (commSpanClosure_starProjection_mem M K hpM').1) :
    (compressionCommutantEquiv M K hpM' S).1 = compSub K (liftSub (commSpanClosure M K) S.1) := by
  rfl

/-- If `M` is injective and $P_K \in M'$, then $(P_K M' P_K)'$ is injective. -/
theorem IsInjective.commutant_reduceVNA {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] [CompleteSpace K]
    (hpM' : K.starProjection ∈ M.commutant) :
    (M.commutant.reduceVNA K hpM').commutant.IsInjective :=
  PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv
    (hM.reduceVNA (commSpanClosure_starProjection_mem M K hpM').1)
    (compressionCommutantEquiv M K hpM')

/-- When `commSpanClosure M K = ⊤` (for example when `K` contains a separating vector of `M`),
the reduced commutant `(reduceVNA M.commutant K hpM').commutant` is `⋆`-isomorphic to `M`. -/
def compressionCommutantEquivOfTop (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    (htop : commSpanClosure M K = ⊤) :
    M ≃⋆ₐ[ℂ] (reduceVNA M.commutant K hpM').commutant := by
  let L := commSpanClosure M K
  let hzM : L.starProjection ∈ M := (commSpanClosure_starProjection_mem M K hpM').1
  have hP1 : L.starProjection = 1 := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (by rw [show L = ⊤ from htop]; trivial)
  let eTop : M ≃⋆ₐ[ℂ] reduceVNA M L hzM :=
    { toFun := fun a ↦ ⟨compSub L a.1, compSub_mem_reduceVNA hzM a.2⟩
      invFun := fun S ↦ ⟨liftSub L S.1, S.2⟩
      left_inv := fun a ↦ Subtype.ext <| by
        change liftSub L (compSub L a.1) = a.1
        rw [liftSub_compSub, hP1, one_mul, mul_one]
      right_inv := fun S ↦ Subtype.ext (compSub_liftSub L S.1)
      map_mul' := fun a b ↦ Subtype.ext <|
        compSub_mul_of_commute (by rw [hP1, one_mul, mul_one])
      map_add' := fun a b ↦ Subtype.ext (compSub_add L a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (compSub_smul L c a.1)
      map_star' := fun a ↦ Subtype.ext (compSub_star L a.1) }
  exact eTop.trans (compressionCommutantEquiv M K hpM')

/-- Explicit compression formula for `compressionCommutantEquivOfTop M K hpM' htop`. -/
theorem compressionCommutantEquivOfTop_apply (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    (htop : commSpanClosure M K = ⊤) (a : M) :
    (compressionCommutantEquivOfTop M K hpM' htop a).1 = compSub K a.1 := by
  change compSub K (liftSub (commSpanClosure M K) (compSub (commSpanClosure M K) a.1)) =
    compSub K a.1
  have hP1 : (commSpanClosure M K).starProjection = 1 := by
    ext v
    exact Submodule.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)
  rw [liftSub_compSub, hP1, one_mul, mul_one]

end CompressionCommutant

section CommutantInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed subspace generated by finitely many $M$-cyclic subspaces. -/
def finCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) : Submodule ℂ H :=
  (⨆ ξ ∈ F, M.cyclicSubspace ξ).topologicalClosure

/-- The finite cyclic sum subspace `finCyclicSubspace M F` is norm-closed in `H`. -/
theorem isClosed_finCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) :
    IsClosed (finCyclicSubspace M F : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of the closed finite cyclic sum subspace `finCyclicSubspace M F`. -/
instance instCompleteSpaceFinCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) :
    CompleteSpace (finCyclicSubspace M F) :=
  (isClosed_finCyclicSubspace M F).completeSpace_coe

/-- Existence of the orthogonal projection onto `finCyclicSubspace M F`. -/
instance instHasOrthogonalProjectionFinCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) :
    (finCyclicSubspace M F).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (finCyclicSubspace M F)

/-- Each cyclic subspace `M.cyclicSubspace ξ` for `ξ ∈ F` is contained in
`finCyclicSubspace M F`. -/
theorem cyclicSubspace_le_finCyclicSubspace (M : VonNeumannAlgebra H) {F : Finset H}
    {ξ : H} (hξ : ξ ∈ F) : M.cyclicSubspace ξ ≤ finCyclicSubspace M F :=
  (le_iSup₂ (f := fun x (_ : x ∈ F) ↦ M.cyclicSubspace x) ξ hξ).trans
    (Submodule.le_topologicalClosure _)

/-- Every vector `ξ ∈ F` belongs to `finCyclicSubspace M F`. -/
theorem mem_finCyclicSubspace_of_mem (M : VonNeumannAlgebra H) {F : Finset H}
    {ξ : H} (hξ : ξ ∈ F) : ξ ∈ finCyclicSubspace M F :=
  cyclicSubspace_le_finCyclicSubspace M hξ (M.self_mem_cyclicSubspace ξ)

/-- The orthogonal projection onto `finCyclicSubspace M F` lies in the commutant `M.commutant`. -/
theorem starProjection_finCyclicSubspace_mem_commutant (M : VonNeumannAlgebra H) (F : Finset H) :
    (finCyclicSubspace M F).starProjection ∈ M.commutant := by
  have hinv (a : H →L[ℂ] H) (ha : a ∈ M) :
      ∀ y ∈ finCyclicSubspace M F, a y ∈ finCyclicSubspace M F := by
    have hle : finCyclicSubspace M F ≤ (finCyclicSubspace M F).comap a.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_finCyclicSubspace M F).preimage a.continuous)
      refine iSup₂_le fun ξ hξ y hy ↦ ?_
      have hsub : (M.cyclicSubspace ξ : Set H) ⊆
          ((finCyclicSubspace M F).comap a.toLinearMap : Set H) := by
        rw [M.coe_cyclicSubspace ξ]
        refine closure_minimal ?_ ((isClosed_finCyclicSubspace M F).preimage a.continuous)
        rintro _ ⟨s, hs, rfl⟩
        change a (s ξ) ∈ finCyclicSubspace M F
        rw [← mul_apply_eq_comp]
        exact cyclicSubspace_le_finCyclicSubspace M hξ
          (M.apply_mem_cyclicSubspace (mul_mem ha hs) ξ)
      exact hsub hy
    exact fun y hy ↦ hle hy
  rw [mem_commutant_iff]
  intro a ha
  exact starProjection_comm_of_invariant (hinv a ha) (hinv (star a) (star_mem ha))

/-- For every nonempty finite subset `F ⊆ H`, if `M` is injective then the reduced commutant
`reduceVNA M.commutant (finCyclicSubspace M F)` is injective. -/
theorem isInjective_reduceVNA_finCyclic {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {F : Finset H} (hF : F.Nonempty) :
    (reduceVNA M.commutant (finCyclicSubspace M F)
      (starProjection_finCyclicSubspace_mem_commutant M F)).IsInjective := by
  let K := finCyclicSubspace M F
  let hpF' : K.starProjection ∈ M.commutant := starProjection_finCyclicSubspace_mem_commutant M F
  let N := reduceVNA M.commutant K hpF'
  have hN'_inj : N.commutant.IsInjective := hM.commutant_reduceVNA hpF'
  let n : ℕ := F.card
  have hn : 0 < n := hF.card_pos
  let eqv : Fin n ≃ F := F.equivFin.symm
  let D : VonNeumannAlgebra (Hn K n) := diagVNA N n
  have hD'_inj : D.commutant.IsInjective := by
    rw [commutant_diagVNA]
    exact hN'_inj.matrixVNA n
  let Ξ : Hn K n := WithLp.toLp 2 fun i ↦
    ⟨(eqv i).1, mem_finCyclicSubspace_of_mem M (eqv i).2⟩
  have hΞ_sep : D.IsSeparatingVector Ξ := by
    rw [isSeparatingVector_iff]
    rintro d ⟨S, hSN, rfl⟩ h0
    have hS0 : S = 0 := by
      have hker : K ≤ LinearMap.ker (liftSub K S : H →ₗ[ℂ] H) := by
        refine Submodule.topologicalClosure_minimal _ ?_ (liftSub K S).isClosed_ker
        refine iSup₂_le fun ξ hξ ↦ ?_
        have hSξ : liftSub K S ξ = 0 := by
          let i : Fin n := eqv.symm ⟨ξ, hξ⟩
          have hi := congrArg (fun v : Hn K n ↦ (v i : H)) h0
          have hξ_eq : (eqv i).1 = ξ := congrArg Subtype.val (eqv.apply_symm_apply ⟨ξ, hξ⟩)
          have hsub : Ξ i = ⟨ξ, mem_finCyclicSubspace_of_mem M hξ⟩ := Subtype.ext hξ_eq
          have h1 : (S ⟨ξ, mem_finCyclicSubspace_of_mem M hξ⟩ : H) = 0 := by
            simpa [PiLp.diagStarAlgHom_apply, hsub] using hi
          have hproj : K.orthogonalProjectionOnto ξ = ⟨ξ, mem_finCyclicSubspace_of_mem M hξ⟩ :=
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
              ⟨ξ, mem_finCyclicSubspace_of_mem M hξ⟩
          rw [liftSub_apply, hproj]
          exact h1
        intro y hy
        have hsub : (M.cyclicSubspace ξ : Set H) ⊆
            (LinearMap.ker (liftSub K S : H →ₗ[ℂ] H) : Set H) := by
          rw [M.coe_cyclicSubspace ξ]
          refine closure_minimal ?_ (liftSub K S).isClosed_ker
          rintro _ ⟨a, ha, rfl⟩
          change liftSub K S (a ξ) = 0
          have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp hSN a ha) ξ
          simpa [mul_apply_eq_comp, hSξ] using hcomm.symm
        exact hsub hy
      ext y
      have hy0 : liftSub K S y.1 = 0 := hker y.2
      simpa [liftSub_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using hy0
    rw [hS0, map_zero]
  let L := D.cyclicSubspace Ξ
  have hL_closed : IsClosed (L : Set (Hn K n)) := D.isClosed_cyclicSubspace Ξ
  have : CompleteSpace L := hL_closed.completeSpace_coe
  let hL' : L.starProjection ∈ D.commutant := D.starProjection_cyclicSubspace_mem_commutant Ξ
  let Ntilde : VonNeumannAlgebra L := (reduceVNA D.commutant L hL').commutant
  have htop : commSpanClosure D L = ⊤ := by
    rw [eq_top_iff]
    have hcyc' : D.commutant.IsCyclicVector Ξ :=
      D.isSeparatingVector_iff_isCyclicVector_commutant.mp hΞ_sep
    rw [isCyclicVector_iff] at hcyc'
    rw [← hcyc']
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_commSpanClosure D L)
    rintro _ ⟨b', hb', rfl⟩
    refine Submodule.le_topologicalClosure _
      ⟨Finsupp.single ⟨b', hb'⟩ ⟨Ξ, D.self_mem_cyclicSubspace Ξ⟩, ?_⟩
    simp [commEval_single]
  let eD : D ≃⋆ₐ[ℂ] Ntilde := compressionCommutantEquivOfTop D L hL' htop
  let ΞL : L := ⟨Ξ, D.self_mem_cyclicSubspace Ξ⟩
  have hΞL_cyc : Ntilde.IsCyclicVector ΞL := by
    rw [isCyclicVector_iff, eq_top_iff]
    intro y _
    rw [← SetLike.mem_coe, Ntilde.coe_cyclicSubspace, Metric.mem_closure_iff]
    intro ε hε
    have hy : y.1 ∈ closure ((fun d : Hn K n →L[ℂ] Hn K n ↦ d Ξ) '' (D : Set _)) := by
      have := y.2
      rwa [← SetLike.mem_coe, D.coe_cyclicSubspace] at this
    obtain ⟨_, ⟨d, hd, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε
    have hd_mem : compSub L d ∈ Ntilde := by
      rw [← compressionCommutantEquivOfTop_apply D L hL' htop ⟨d, hd⟩]
      exact (eD ⟨d, hd⟩).2
    have hact : (compSub L d ΞL : Hn K n) = d Ξ :=
      compSub_apply_val_of_commute (mem_commutant_iff.mp hL' d hd).symm ΞL
    refine ⟨compSub L d ΞL, ⟨compSub L d, hd_mem, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, hact]
    exact hdist
  have hΞL_sep : Ntilde.IsSeparatingVector ΞL := by
    rw [isSeparatingVector_iff]
    intro S hS h0
    obtain ⟨⟨d, hd⟩, hdeq⟩ := eD.surjective ⟨S, hS⟩
    have hS_eq : S = compSub L d :=
      (congrArg Subtype.val hdeq.symm).trans
        (compressionCommutantEquivOfTop_apply D L hL' htop ⟨d, hd⟩)
    have hd0 : d Ξ = 0 := by
      have h1 := compSub_apply_val_of_commute (mem_commutant_iff.mp hL' d hd).symm ΞL
      rw [← hS_eq, h0] at h1
      exact h1.symm
    have hd_zero : d = 0 := hΞ_sep hd hd0
    rw [hS_eq, hd_zero, compSub_zero]
  have hNtilde'_inj : Ntilde.commutant.IsInjective := by
    change (reduceVNA D.commutant L hL').commutant.commutant.IsInjective
    rw [VonNeumannAlgebra.commutant_commutant]
    exact hD'_inj.reduceVNA hL'
  have hΞL_cyc' : Ntilde.commutant.IsCyclicVector ΞL :=
    Ntilde.isSeparatingVector_iff_isCyclicVector_commutant.mp hΞL_sep
  have hΞL_sep' : Ntilde.commutant.IsSeparatingVector ΞL :=
    Ntilde.isCyclicVector_iff_isSeparatingVector_commutant.mp hΞL_cyc
  obtain ⟨J, hJ_inv, hJ_inner, hJ_mem⟩ := exists_tomita_conjugation hΞL_cyc' hΞL_sep'
  have hNtilde_inj : Ntilde.IsInjective := by
    have h := PaperLib.VonNeumannAlgebra.IsInjective.commutant_of_antiunitary
      hNtilde'_inj J hJ_inv hJ_inner hJ_mem
    rwa [Ntilde.commutant_commutant] at h
  exact (PaperLib.VonNeumannAlgebra.isInjective_iff_of_starAlgEquiv
    ((diagVNAEquiv N hn).trans eD)).mpr hNtilde_inj

/-- If a concrete von Neumann algebra `M` is injective, then its commutant `M.commutant` is
injective. -/
theorem isInjective_commutant_of_isInjective {M : VonNeumannAlgebra H} (hM : M.IsInjective) :
    M.commutant.IsInjective := by
  classical
  have hex (F : Finset H) : ∃ Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H),
      (∀ T : H →L[ℂ] H, Φ T ∈ M.commutant) ∧
      (∀ T : H →L[ℂ] H, ‖Φ T‖ ≤ ‖T‖) ∧
      (F.Nonempty → ∀ b' ∈ M.commutant,
        Φ b' = (finCyclicSubspace M F).starProjection * b' *
          (finCyclicSubspace M F).starProjection) := by
    by_cases hF : F.Nonempty
    · let K := finCyclicSubspace M F
      let hpF' : K.starProjection ∈ M.commutant :=
        starProjection_finCyclicSubspace_mem_commutant M F
      obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp (isInjective_reduceVNA_finCyclic hM hF)
      let E0 : (K →L[ℂ] K) →CP (K →L[ℂ] K) :=
        cpComp' (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
          (reduceVNA M.commutant K hpF').toStarSubalgebra.subtype) E.toCompletelyPositiveMap
      let Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
        cpComp' (cpConj K.orthogonalProjectionOnto) (cpComp' E0 (cpConj K.subtypeL))
      have hΦ_eq (T : H →L[ℂ] H) : Φ T = liftSub K (E (compSub K T)).1 := by
        simp only [Φ, E0, cpComp'_apply]
        rw [← compSub_eq_cpConj K T, ← liftSub_eq_cpConj K]
        rfl
      refine ⟨Φ, fun T ↦ ?_, fun T ↦ ?_, fun _ b' hb' ↦ ?_⟩
      · rw [hΦ_eq]
        exact (E (compSub K T)).2
      · rw [hΦ_eq]
        calc ‖liftSub K (E (compSub K T)).1‖
            ≤ ‖(E (compSub K T)).1‖ := norm_liftSub_le K _
          _ ≤ ‖compSub K T‖ := E.norm_map_le (compSub K T)
          _ ≤ ‖T‖ := norm_compSub_le K T
      · rw [hΦ_eq]
        have hEq : E (compSub K b') = ⟨compSub K b', compSub_mem_reduceVNA hpF' hb'⟩ :=
          E.map_inclusion ⟨compSub K b', compSub_mem_reduceVNA hpF' hb'⟩
        rw [hEq, liftSub_compSub]
    · let Φ0 : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
        { toLinearMap := 0
          map_cstarMatrix_nonneg' := fun k _ _ ↦ by
            rw [PaperLib.CStarMatrix.clm_nonneg_iff]
            intro v; simp [CStarMatrix.map_apply] }
      exact ⟨Φ0, fun _ ↦ M.commutant.zero_mem,
        fun T ↦ by change ‖(0 : H →L[ℂ] H)‖ ≤ ‖T‖; simp, fun hne ↦ (hF hne).elim⟩
  choose Φ hΦ_mem hΦ_norm hΦ_fix using hex
  refine PaperLib.VonNeumannAlgebra.isInjective_of_cp_wot_approx Φ hΦ_mem hΦ_norm
    fun b' hb' ξ η ↦ ?_
  refine tendsto_atTop_of_eventually_const (i₀ := ({ξ, η} : Finset H)) fun F hF ↦ ?_
  have hξ : ξ ∈ F := hF (by simp)
  have hη : η ∈ F := hF (by simp)
  have hne : F.Nonempty := ⟨ξ, hξ⟩
  rw [hΦ_fix F hne b' hb']
  have hPξ : (finCyclicSubspace M F).starProjection ξ = ξ :=
    Submodule.starProjection_eq_self_iff.mpr (mem_finCyclicSubspace_of_mem M hξ)
  have hPη : (finCyclicSubspace M F).starProjection η = η :=
    Submodule.starProjection_eq_self_iff.mpr (mem_finCyclicSubspace_of_mem M hη)
  change ⟪ξ, (finCyclicSubspace M F).starProjection
    (b' ((finCyclicSubspace M F).starProjection η))⟫_ℂ = ⟪ξ, b' η⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,
    (isSelfAdjoint_starProjection (finCyclicSubspace M F)).adjoint_eq, hPξ, hPη]

/-- **Commutant invariance of injectivity:** a concrete von Neumann algebra `M` is injective if
and only if its commutant `M.commutant` is injective. -/
theorem connes_injective_commutant_iff_proof (M : VonNeumannAlgebra H) :
    M.IsInjective ↔ M.commutant.IsInjective :=
  ⟨isInjective_commutant_of_isInjective, fun h ↦ by
    simpa [M.commutant_commutant] using isInjective_commutant_of_isInjective h⟩

end CommutantInvariance

end VonNeumannAlgebra

end
