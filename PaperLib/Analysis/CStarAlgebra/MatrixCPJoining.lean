module

public import PaperLib.Analysis.CStarAlgebra.MatrixRadonNikodym
public import PaperLib.MeasureTheory.Geometric.ComplexStiefelPolar
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Matrix Conjugation and Block-Diagonal Joinings for Completely Positive Maps

This module develops rectangular matrix conjugation `a^* (·) a`, approximate association,
and block-diagonal joinings `φ ⊕ ψ` with diagonal block projections for matrix-valued
completely positive maps `WeakMatrixMap A k` on a unital complex $C^*$-algebra `A`:

* `CStarAlgebra.matrixConjCP`: rectangular matrix conjugation `φ ↦ a^* φ(·) a` on
  `WeakMatrixMap A k`, its pairing adjointness, CP cone invariance, weak* continuity, and
  pullback of `typicalTuples`;
* `CStarAlgebra.ApproxAssociated`: approximate association of a matrix map to a representation
  and neighborhood propagation of nonempty typical tuple sets from the minimal dilation;
* `CStarAlgebra.diagJoinCP`, `CStarAlgebra.diagBlockLeft`, `CStarAlgebra.diagBlockRight`:
  block-diagonal joinings `φ ⊕ ψ`, diagonal block projections, and CP cone preservation.

All results are proved under standard Lean axioms.

## Main declarations

* `CStarAlgebra.matrixConjCP`, `CStarAlgebra.matrixConjCP_repType`,
  `CStarAlgebra.matrixPairing_matrixConjCP`, `CStarAlgebra.matrixConjCP_mem_cpCone`,
  `CStarAlgebra.continuous_matrixConjCP`,
  `CStarAlgebra.exists_nhds_matrixApply_typicalTuples_subset`:
  rectangular matrix conjugation on `WeakMatrixMap` and typical-tuple pullback.
* `CStarAlgebra.ApproxAssociated`,
  `CStarAlgebra.exists_nhds_nonempty_typicalTuples_of_approxAssociated`: approximate association to
  a representation and neighborhood propagation of nonempty typical tuples.
* `CStarAlgebra.diagJoinCP`, `CStarAlgebra.diagJoinCP_mem_cpCone`,
  `CStarAlgebra.diagJoinCP_mem_ucpSpace`, `CStarAlgebra.diagBlockLeft`,
  `CStarAlgebra.diagBlockRight`, `CStarAlgebra.diagBlockLeft_diagJoinCP`,
  `CStarAlgebra.diagBlockRight_diagJoinCP`:
  block-diagonal joinings and diagonal block projections.
-/

open scoped ComplexOrder InnerProductSpace Matrix Pointwise Topology

public section

namespace CStarAlgebra

universe u v

/-! ### Section 1: Matrix Conjugation and Approximate Association -/

section MatrixConj

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma cstarMatrix_sum_apply {ι : Type*} (s : Finset ι) {k : ℕ}
    (f : ι → CStarMatrix (Fin k) (Fin k) ℂ) (r c : Fin k) :
    (∑ x ∈ s, f x) r c = ∑ x ∈ s, (f x) r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CStarMatrix.add_apply, ih]

private lemma continuous_finset_sum' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def conjEntryCLM {k : ℕ} (φ : WeakMatrixMap A k) (x y : A)
    (i j : Fin k) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (x * b * y))) i j
      map_add' := fun b₁ b₂ ↦ by
        rw [mul_add, add_mul, map_add]
        change ((ofWeakMatrixMap φ) (x * b₁ * y) + (ofWeakMatrixMap φ) (x * b₂ * y)) i j = _
        rw [CStarMatrix.add_apply]; rfl
      map_smul' := fun c b ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul]
        change (c • (ofWeakMatrixMap φ) (x * b * y)) i j = _
        rw [CStarMatrix.smul_apply]; rfl }
    (‖ofWeakMatrixMap φ‖ * (‖x‖ * ‖y‖))
    (fun b ↦ by
      calc ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (x * b * y))) i j‖
          ≤ ‖ofWeakMatrixMap φ (x * b * y)‖ :=
            CStarMatrix.norm_entry_le_norm (M := ofWeakMatrixMap φ (x * b * y)) (i := i) (j := j)
        _ ≤ ‖ofWeakMatrixMap φ‖ * ‖x * b * y‖ := (ofWeakMatrixMap φ).le_opNorm _
        _ ≤ ‖ofWeakMatrixMap φ‖ * (‖x‖ * ‖b‖ * ‖y‖) := by
          gcongr
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖ofWeakMatrixMap φ‖ * (‖x‖ * ‖y‖) * ‖b‖ := by ring)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma conjEntryCLM_apply {k : ℕ} (φ : WeakMatrixMap A k) (x y : A)
    (i j : Fin k) (b : A) :
    conjEntryCLM φ x y i j b = (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (x * b * y))) i j :=
  rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Conjugation `φ ↦ a^* φ(·) a` of a matrix-valued map `φ : WeakMatrixMap A k` by a
rectangular matrix `a : Matrix (Fin ℓ) (Fin k) A`. -/
noncomputable def matrixConjCP {k ℓ : ℕ} (a : Matrix (Fin ℓ) (Fin k) A)
    (φ : WeakMatrixMap A k) : WeakMatrixMap A ℓ :=
  toWeakMatrixMap
    (∑ r : Fin ℓ, ∑ s : Fin ℓ,
      (∑ i : Fin k, ∑ j : Fin k, conjEntryCLM φ (star (a r i)) (a s j) i j).smulRight
        (CStarMatrix.ofMatrix (Matrix.single r s (1 : ℂ))))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Entrywise evaluation of `CStarAlgebra.matrixConjCP`. -/
@[simp] theorem matrixConjCP_apply_entry {k ℓ : ℕ} (a : Matrix (Fin ℓ) (Fin k) A)
    (φ : WeakMatrixMap A k) (b : A) (r s : Fin ℓ) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (matrixConjCP a φ) b)) r s =
      ∑ i : Fin k, ∑ j : Fin k,
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (star (a r i) * b * a s j))) i j := by
  dsimp only [matrixConjCP]
  rw [ofWeakMatrixMap_toWeakMatrixMap]
  have heval : (CStarMatrix.ofMatrix.symm
      ((∑ r' : Fin ℓ, ∑ s' : Fin ℓ,
        (∑ i : Fin k, ∑ j : Fin k, conjEntryCLM φ (star (a r' i)) (a s' j) i j).smulRight
          (CStarMatrix.ofMatrix (Matrix.single r' s' (1 : ℂ)))) b)) r s =
      ((∑ r' : Fin ℓ, ∑ s' : Fin ℓ,
        (∑ i : Fin k, ∑ j : Fin k, conjEntryCLM φ (star (a r' i)) (a s' j) i j).smulRight
          (CStarMatrix.ofMatrix (Matrix.single r' s' (1 : ℂ)))) b) r s := rfl
  rw [heval, sum_apply, cstarMatrix_sum_apply, Finset.sum_eq_single r]
  · rw [sum_apply, cstarMatrix_sum_apply, Finset.sum_eq_single s]
    · simp [conjEntryCLM_apply, Matrix.single]
    · intro s' _ hs'
      rw [ContinuousLinearMap.smulRight_apply, CStarMatrix.smul_apply, smul_eq_mul]
      have h0 : (CStarMatrix.ofMatrix (Matrix.single r s' (1 : ℂ))) r s = 0 :=
        Matrix.single_apply_of_ne r s' 1 r s (fun h ↦ hs' h.2)
      rw [h0, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro r' _ hr'
    rw [sum_apply, cstarMatrix_sum_apply]
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, CStarMatrix.smul_apply, smul_eq_mul]
    have h0 : (CStarMatrix.ofMatrix (Matrix.single r' s' (1 : ℂ))) r s = 0 :=
      Matrix.single_apply_of_ne r' s' 1 r s (fun h ↦ hr' h.1)
    rw [h0, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `CStarAlgebra.matrixConjCP`. -/
theorem matrixConjCP_def {k ℓ : ℕ} (a : Matrix (Fin ℓ) (Fin k) A) (φ : WeakMatrixMap A k) :
    matrixConjCP a φ =
      toWeakMatrixMap
        (∑ r : Fin ℓ, ∑ s : Fin ℓ,
          (∑ i : Fin k, ∑ j : Fin k,
            (LinearMap.mkContinuous
              { toFun := fun b ↦
                  (CStarMatrix.ofMatrix.symm
                    (ofWeakMatrixMap φ (star (a r i) * b * a s j))) i j
                map_add' := fun b₁ b₂ ↦ by
                  rw [mul_add, add_mul, map_add]
                  change ((ofWeakMatrixMap φ) (star (a r i) * b₁ * a s j) +
                    (ofWeakMatrixMap φ) (star (a r i) * b₂ * a s j)) i j = _
                  rw [CStarMatrix.add_apply]; rfl
                map_smul' := fun c b ↦ by
                  rw [mul_smul_comm, smul_mul_assoc, map_smul]
                  change (c • (ofWeakMatrixMap φ) (star (a r i) * b * a s j)) i j = _
                  rw [CStarMatrix.smul_apply]; rfl }
              (‖ofWeakMatrixMap φ‖ * (‖star (a r i)‖ * ‖a s j‖))
              (fun b ↦ by
                calc ‖(CStarMatrix.ofMatrix.symm
                        (ofWeakMatrixMap φ (star (a r i) * b * a s j))) i j‖
                    ≤ ‖ofWeakMatrixMap φ (star (a r i) * b * a s j)‖ :=
                      CStarMatrix.norm_entry_le_norm
                        (M := ofWeakMatrixMap φ (star (a r i) * b * a s j)) (i := i) (j := j)
                  _ ≤ ‖ofWeakMatrixMap φ‖ * ‖star (a r i) * b * a s j‖ :=
                      (ofWeakMatrixMap φ).le_opNorm _
                  _ ≤ ‖ofWeakMatrixMap φ‖ * (‖star (a r i)‖ * ‖b‖ * ‖a s j‖) := by
                    gcongr
                    exact (norm_mul_le _ _).trans
                      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
                  _ = ‖ofWeakMatrixMap φ‖ * (‖star (a r i)‖ * ‖a s j‖) * ‖b‖ := by
                    ring))).smulRight
            (CStarMatrix.ofMatrix (Matrix.single r s (1 : ℂ)))) := by
  rfl

/-- Compatibility of `CStarAlgebra.matrixConjCP` with `CStarAlgebra.repType` and
`StarAlgHom.matrixApply`. -/
theorem matrixConjCP_repType {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k ℓ : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (a : Matrix (Fin ℓ) (Fin k) A) :
    matrixConjCP a (repType π v) = repType π (π.matrixApply a v) := by
  apply weakMatrixMap_ext; intro b r s
  rw [matrixConjCP_apply_entry, repType_apply_entry, StarAlgHom.matrixApply_apply,
    StarAlgHom.matrixApply_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [repType_apply_entry, map_mul, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  change ⟪v i, (π (a r i)).adjoint (π b (π (a s j) (v j)))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Adjoint transformation identity for `CStarAlgebra.matrixPairing` under
`CStarAlgebra.matrixConjCP`. -/
theorem matrixPairing_matrixConjCP {k ℓ : ℕ} (a : Matrix (Fin ℓ) (Fin k) A)
    (φ : WeakMatrixMap A k) (b : CStarMatrix (Fin ℓ) (Fin ℓ) A) :
    (ℓ : ℂ) * matrixPairing ℓ (ofWeakMatrixMap (matrixConjCP a φ)) b =
      (k : ℂ) * matrixPairing k (ofWeakMatrixMap φ)
        (CStarMatrix.ofMatrix (aᴴ * CStarMatrix.ofMatrix.symm b * a)) := by
  have hL : (ℓ : ℂ) * matrixPairing ℓ (ofWeakMatrixMap (matrixConjCP a φ)) b =
      ∑ r : Fin ℓ, ∑ s : Fin ℓ,
        (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap (matrixConjCP a φ) (CStarMatrix.ofMatrix.symm b r s))) r s := by
    by_cases hℓ : ℓ = 0
    · subst hℓ; simp [matrixPairing_apply]
    · rw [matrixPairing_apply, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ), one_mul]
  have hR : (k : ℂ) * matrixPairing k (ofWeakMatrixMap φ)
      (CStarMatrix.ofMatrix (aᴴ * CStarMatrix.ofMatrix.symm b * a)) =
      ∑ i : Fin k, ∑ j : Fin k,
        (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap φ ((aᴴ * CStarMatrix.ofMatrix.symm b * a) i j))) i j := by
    by_cases hk : k = 0
    · subst hk; simp [matrixPairing_apply]
    · rw [matrixPairing_apply, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_mul]
      rfl
  rw [hL, hR]
  simp_rw [matrixConjCP_apply_entry]
  have hmat : ∀ i j : Fin k,
      (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap φ ((aᴴ * CStarMatrix.ofMatrix.symm b * a) i j))) i j =
      ∑ r : Fin ℓ, ∑ s : Fin ℓ,
        (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap φ (star (a r i) * (CStarMatrix.ofMatrix.symm b r s) * a s j))) i j := by
    intro i j
    have hent : (aᴴ * CStarMatrix.ofMatrix.symm b * a) i j =
        ∑ r : Fin ℓ, ∑ s : Fin ℓ, star (a r i) * (CStarMatrix.ofMatrix.symm b r s) * a s j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hent, map_sum]
    have hsum1 : ∀ f : Fin ℓ → CStarMatrix (Fin k) (Fin k) ℂ,
        (CStarMatrix.ofMatrix.symm (∑ r : Fin ℓ, f r)) i j =
          ∑ r : Fin ℓ, (CStarMatrix.ofMatrix.symm (f r)) i j :=
      fun f ↦ cstarMatrix_sum_apply Finset.univ f i j
    rw [hsum1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]
    exact hsum1 fun s ↦ ofWeakMatrixMap φ (star (a r i) * (CStarMatrix.ofMatrix.symm b r s) * a s j)
  simp_rw [hmat]
  let g : Fin ℓ → Fin ℓ → Fin k → Fin k → ℂ := fun r s i j ↦
    (CStarMatrix.ofMatrix.symm
      (ofWeakMatrixMap φ (star (a r i) * (CStarMatrix.ofMatrix.symm b r s) * a s j))) i j
  change (∑ r : Fin ℓ, ∑ s : Fin ℓ, ∑ i : Fin k, ∑ j : Fin k, g r s i j) =
      ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin ℓ, ∑ s : Fin ℓ, g r s i j
  calc (∑ r : Fin ℓ, ∑ s : Fin ℓ, ∑ i : Fin k, ∑ j : Fin k, g r s i j)
      = ∑ r : Fin ℓ, ∑ i : Fin k, ∑ s : Fin ℓ, ∑ j : Fin k, g r s i j := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ r : Fin ℓ, ∑ i : Fin k, ∑ j : Fin k, ∑ s : Fin ℓ, g r s i j := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ i : Fin k, ∑ r : Fin ℓ, ∑ j : Fin k, ∑ s : Fin ℓ, g r s i j := Finset.sum_comm
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin ℓ, ∑ s : Fin ℓ, g r s i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Matrix conjugation `CStarAlgebra.matrixConjCP` preserves the completely positive cone. -/
theorem matrixConjCP_mem_cpCone {k ℓ : ℕ} (a : Matrix (Fin ℓ) (Fin k) A)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    matrixConjCP a φ ∈ cpCone A ℓ := by
  have hrep : matrixConjCP a φ =
      repType (minDilationRep hφ) ((minDilationRep hφ).matrixApply a (minDilationTuple hφ)) := by
    calc matrixConjCP a φ
        = matrixConjCP a (repType (minDilationRep hφ) (minDilationTuple hφ)) := by
          rw [repType_minDilation hφ]
      _ = repType (minDilationRep hφ)
            ((minDilationRep hφ).matrixApply a (minDilationTuple hφ)) :=
          matrixConjCP_repType _ _ _
  rw [hrep]
  exact repType_mem_cpCone _ _

omit [PartialOrder A] [StarOrderedRing A] in
/-- Matrix conjugation `CStarAlgebra.matrixConjCP` is weak*-continuous. -/
theorem continuous_matrixConjCP {k ℓ : ℕ} (a : Matrix (Fin ℓ) (Fin k) A) :
    Continuous (matrixConjCP a) := by
  rw [weakMatrixMap_continuous_iff]; intro b r s
  have hfun : (fun φ : WeakMatrixMap A k ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (matrixConjCP a φ) b)) r s) =
      fun φ ↦ ∑ i : Fin k, ∑ j : Fin k,
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (star (a r i) * b * a s j))) i j := by
    ext φ; exact matrixConjCP_apply_entry a φ b r s
  rw [hfun]
  refine continuous_finset_sum' _ _ fun i _ ↦ continuous_finset_sum' _ _ fun j _ ↦ ?_
  exact (weakMatrixMap_continuous_iff.mp continuous_id) (star (a r i) * b * a s j) i j

/-- Neighborhood pullback of `CStarAlgebra.typicalTuples` under `StarAlgHom.matrixApply`. -/
theorem exists_nhds_matrixApply_typicalTuples_subset {k ℓ : ℕ}
    (a : Matrix (Fin ℓ) (Fin k) A) (φ : WeakMatrixMap A k)
    {U : Set (WeakMatrixMap A ℓ)} (hU : U ∈ nhds (matrixConjCP a φ)) :
    ∃ V ∈ nhds φ,
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
        π.matrixApply a '' typicalTuples π V ⊆ typicalTuples π U := by
  refine ⟨(matrixConjCP a) ⁻¹' U, (continuous_matrixConjCP a).continuousAt hU, ?_⟩
  intro H _ _ _ π
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_typicalTuples_iff, Set.mem_preimage] at hv
  rw [mem_typicalTuples_iff, ← matrixConjCP_repType]
  exact hv

/-- A map `ψ : WeakMatrixMap A ℓ` is approximately associated to a representation `π` if it lies
in the weak* closure of `Set.range (repType (k := ℓ) π)`. -/
def ApproxAssociated {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ℓ : ℕ} (ψ : WeakMatrixMap A ℓ) : Prop :=
  ψ ∈ closure (Set.range (repType (k := ℓ) π))

/-- Definitional unfolding of `CStarAlgebra.ApproxAssociated`. -/
theorem approxAssociated_def {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ℓ : ℕ} (ψ : WeakMatrixMap A ℓ) :
    ApproxAssociated π ψ = (ψ ∈ closure (Set.range (repType (k := ℓ) π))) := by
  rfl

/-- Characterization of `CStarAlgebra.ApproxAssociated`. -/
@[simp, grind =] theorem approxAssociated_iff {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ℓ : ℕ}
    {ψ : WeakMatrixMap A ℓ} :
    ApproxAssociated π ψ ↔ ψ ∈ closure (Set.range (repType (k := ℓ) π)) :=
  Iff.rfl

omit [PartialOrder A] [StarOrderedRing A] in
private lemma denseRange_matrixApply_of_isCyclicSet {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k ℓ : ℕ}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hcyc : π.IsCyclicSet (Set.range v.ofLp)) :
    DenseRange (fun a : Matrix (Fin ℓ) (Fin k) A ↦ π.matrixApply a v) := by
  have hrow_dense : ∀ _ : Fin ℓ,
      DenseRange (fun row : Fin k → A ↦ ∑ j : Fin k, π (row j) (v j)) := by
    intro _
    rw [StarAlgHom.isCyclicSet_iff] at hcyc
    have hsub : (Submodule.span ℂ (⋃ x : A, π x '' Set.range v.ofLp) : Set H) ⊆
        Set.range (fun row : Fin k → A ↦ ∑ j : Fin k, π (row j) (v j)) := by
      intro ξ hξ
      induction hξ using Submodule.span_induction with
      | mem y hy =>
        rcases Set.mem_iUnion.mp hy with ⟨x, _, ⟨j, rfl⟩, rfl⟩
        classical
        refine ⟨fun j' ↦ if j' = j then x else 0, ?_⟩
        dsimp only
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro hj; exact absurd (Finset.mem_univ j) hj
      | zero => exact ⟨0, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨r₁, rfl⟩; rcases ih₂ with ⟨r₂, rfl⟩
        exact ⟨r₁ + r₂, by simp [Finset.sum_add_distrib]⟩
      | smul c x₁ _ ih₁ =>
        rcases ih₁ with ⟨r₁, rfl⟩
        exact ⟨c • r₁, by simp [Finset.smul_sum]⟩
    exact hcyc.mono hsub
  rw [DenseRange]
  let S : Set (Fin ℓ → H) :=
    Set.pi Set.univ fun _ : Fin ℓ ↦
      Set.range (fun row : Fin k → A ↦ ∑ j : Fin k, π (row j) (v j))
  have hrange : Set.range (fun a : Matrix (Fin ℓ) (Fin k) A ↦ π.matrixApply a v) =
      (PiLp.homeomorph 2 (fun _ : Fin ℓ ↦ H)) ⁻¹' S := by
    ext w; constructor
    · rintro ⟨a, rfl⟩
      intro r _
      refine ⟨fun j ↦ a r j, ?_⟩
      change (∑ j : Fin k, π (a r j) (v j)) = (π.matrixApply a v) r
      exact (StarAlgHom.matrixApply_apply π a v r).symm
    · intro hw
      choose a ha using fun r ↦ hw r (Set.mem_univ r)
      refine ⟨Matrix.of a, ?_⟩
      ext r
      change (π.matrixApply (Matrix.of a) v) r = w r
      rw [StarAlgHom.matrixApply_apply]
      exact ha r
  rw [hrange, Dense]
  intro w
  rw [← (PiLp.homeomorph 2 (fun _ : Fin ℓ ↦ H)).preimage_closure]
  change (PiLp.homeomorph 2 (fun _ : Fin ℓ ↦ H)) w ∈ closure S
  rw [closure_pi_set]
  intro r _
  exact hrow_dense r (w r)

/-- If `ψ` is approximately associated to the minimal dilation of `φ ∈ cpCone A k`, then every
weak* neighborhood `U` of `ψ` pulls back to a weak* neighborhood `V` of `φ` preserving
nonemptiness of `typicalTuples π` across all representations `π`. -/
theorem exists_nhds_nonempty_typicalTuples_of_approxAssociated {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) {ψ : WeakMatrixMap A ℓ}
    (hψ : ApproxAssociated (minDilationRep hφ) ψ)
    {U : Set (WeakMatrixMap A ℓ)} (hU : U ∈ nhds ψ) :
    ∃ V ∈ nhds φ,
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
        (typicalTuples π V).Nonempty → (typicalTuples π U).Nonempty := by
  have hU_int : interior U ∈ nhds ψ := interior_mem_nhds.mpr hU
  rcases mem_closure_iff_nhds.mp hψ (interior U) hU_int with ⟨_, hmemU, w, rfl⟩
  have hopen_pre : IsOpen ((repType (k := ℓ) (minDilationRep hφ)) ⁻¹' interior U) :=
    isOpen_interior.preimage (continuous_repType (minDilationRep hφ) ℓ)
  have hd_mat := denseRange_matrixApply_of_isCyclicSet (ℓ := ℓ) (minDilationRep hφ)
    (minDilationTuple hφ) (isCyclicSet_minDilation hφ)
  rcases hd_mat.exists_mem_open hopen_pre ⟨w, hmemU⟩ with ⟨a, haU⟩
  have hconj_in : matrixConjCP a φ ∈ interior U := by
    have heq : matrixConjCP a φ =
        repType (minDilationRep hφ)
          ((minDilationRep hφ).matrixApply a (minDilationTuple hφ)) := by
      calc matrixConjCP a φ
          = matrixConjCP a (repType (minDilationRep hφ) (minDilationTuple hφ)) := by
            rw [repType_minDilation hφ]
        _ = repType (minDilationRep hφ)
              ((minDilationRep hφ).matrixApply a (minDilationTuple hφ)) :=
            matrixConjCP_repType _ _ _
    rw [heq]
    exact haU
  obtain ⟨V, hV, hsub⟩ := exists_nhds_matrixApply_typicalTuples_subset a φ
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hconj_in) interior_subset)
  refine ⟨V, hV, fun π ⟨x, hx⟩ ↦ ?_⟩
  exact ⟨π.matrixApply a x, hsub (H := _) π ⟨x, hx, rfl⟩⟩

end MatrixConj

/-! ### Section 2: Diagonal Joinings, Block Projections, and General Joinings -/

section DiagJoining

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private noncomputable def weakEntryCLM {k : ℕ} (φ : WeakMatrixMap A k) (i j : Fin k) :
    A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ b)) i j
      map_add' := fun b₁ b₂ ↦ by
        rw [map_add]
        change ((ofWeakMatrixMap φ) b₁ + (ofWeakMatrixMap φ) b₂) i j = _
        rw [CStarMatrix.add_apply]; rfl
      map_smul' := fun c b ↦ by
        rw [map_smul]
        change (c • (ofWeakMatrixMap φ) b) i j = _
        rw [CStarMatrix.smul_apply]; rfl }
    ‖ofWeakMatrixMap φ‖
    (fun b ↦
      (CStarMatrix.norm_entry_le_norm (M := ofWeakMatrixMap φ b) (i := i) (j := j)).trans
        ((ofWeakMatrixMap φ).le_opNorm b))

omit [PartialOrder A] [StarOrderedRing A] in
private lemma weakEntryCLM_apply {k : ℕ} (φ : WeakMatrixMap A k) (i j : Fin k) (b : A) :
    weakEntryCLM φ i j b = (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ b)) i j := rfl

private noncomputable def diagJoinEntryCLM {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) (r s : Fin (k + ℓ)) : A →L[ℂ] ℂ :=
  Fin.addCases
    (fun i ↦ Fin.addCases (fun j ↦ weakEntryCLM φ i j) (fun _ ↦ 0) s)
    (fun i ↦ Fin.addCases (fun _ ↦ 0) (fun j ↦ weakEntryCLM ψ i j) s)
    r

omit [PartialOrder A] [StarOrderedRing A] in
/-- The block-diagonal joining `φ ⊕ ψ ∈ WeakMatrixMap A (k + ℓ)` of `φ : WeakMatrixMap A k`
and `ψ : WeakMatrixMap A ℓ`. -/
noncomputable def diagJoinCP {k ℓ : ℕ} (φ : WeakMatrixMap A k) (ψ : WeakMatrixMap A ℓ) :
    WeakMatrixMap A (k + ℓ) :=
  toWeakMatrixMap
    (∑ r : Fin (k + ℓ), ∑ s : Fin (k + ℓ),
      (diagJoinEntryCLM φ ψ r s).smulRight
        (CStarMatrix.ofMatrix (Matrix.single r s (1 : ℂ))))

omit [PartialOrder A] [StarOrderedRing A] in
private lemma diagJoinCP_apply_entry_raw {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) (b : A) (r s : Fin (k + ℓ)) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagJoinCP φ ψ) b)) r s =
      diagJoinEntryCLM φ ψ r s b := by
  dsimp only [diagJoinCP]
  rw [ofWeakMatrixMap_toWeakMatrixMap]
  have heval : (CStarMatrix.ofMatrix.symm
      ((∑ r' : Fin (k + ℓ), ∑ s' : Fin (k + ℓ),
        (diagJoinEntryCLM φ ψ r' s').smulRight
          (CStarMatrix.ofMatrix (Matrix.single r' s' (1 : ℂ)))) b)) r s =
      ((∑ r' : Fin (k + ℓ), ∑ s' : Fin (k + ℓ),
        (diagJoinEntryCLM φ ψ r' s').smulRight
          (CStarMatrix.ofMatrix (Matrix.single r' s' (1 : ℂ)))) b) r s := rfl
  rw [heval, sum_apply, cstarMatrix_sum_apply, Finset.sum_eq_single r]
  · rw [sum_apply, cstarMatrix_sum_apply, Finset.sum_eq_single s]
    · simp [Matrix.single]
    · intro s' _ hs'
      rw [ContinuousLinearMap.smulRight_apply, CStarMatrix.smul_apply, smul_eq_mul]
      have h0 : (CStarMatrix.ofMatrix (Matrix.single r s' (1 : ℂ))) r s = 0 :=
        Matrix.single_apply_of_ne r s' 1 r s (fun h ↦ hs' h.2)
      rw [h0, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro r' _ hr'
    rw [sum_apply, cstarMatrix_sum_apply]
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, CStarMatrix.smul_apply, smul_eq_mul]
    have h0 : (CStarMatrix.ofMatrix (Matrix.single r' s' (1 : ℂ))) r s = 0 :=
      Matrix.single_apply_of_ne r' s' 1 r s (fun h ↦ hr' h.1)
    rw [h0, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `CStarAlgebra.diagJoinCP`. -/
theorem diagJoinCP_def {k ℓ : ℕ} (φ : WeakMatrixMap A k) (ψ : WeakMatrixMap A ℓ) :
    diagJoinCP φ ψ =
      toWeakMatrixMap
        (∑ r : Fin (k + ℓ), ∑ s : Fin (k + ℓ),
          (Fin.addCases (m := k) (n := ℓ) (motive := fun _ ↦ A →L[ℂ] ℂ)
            (fun i ↦ Fin.addCases (m := k) (n := ℓ) (motive := fun _ ↦ A →L[ℂ] ℂ)
              (fun j ↦ LinearMap.mkContinuous
                { toFun := fun b ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ b)) i j
                  map_add' := fun b₁ b₂ ↦ by
                    rw [map_add]
                    change ((ofWeakMatrixMap φ) b₁ + (ofWeakMatrixMap φ) b₂) i j = _
                    rw [CStarMatrix.add_apply]; rfl
                  map_smul' := fun c b ↦ by
                    rw [map_smul]
                    change (c • (ofWeakMatrixMap φ) b) i j = _
                    rw [CStarMatrix.smul_apply]; rfl }
                ‖ofWeakMatrixMap φ‖
                (fun b ↦
                  (CStarMatrix.norm_entry_le_norm
                    (M := ofWeakMatrixMap φ b) (i := i) (j := j)).trans
                    ((ofWeakMatrixMap φ).le_opNorm b)))
              (fun _ ↦ 0) s)
            (fun i ↦ Fin.addCases (m := k) (n := ℓ) (motive := fun _ ↦ A →L[ℂ] ℂ)
              (fun _ ↦ 0)
              (fun j ↦ LinearMap.mkContinuous
                { toFun := fun b ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ b)) i j
                  map_add' := fun b₁ b₂ ↦ by
                    rw [map_add]
                    change ((ofWeakMatrixMap ψ) b₁ + (ofWeakMatrixMap ψ) b₂) i j = _
                    rw [CStarMatrix.add_apply]; rfl
                  map_smul' := fun c b ↦ by
                    rw [map_smul]
                    change (c • (ofWeakMatrixMap ψ) b) i j = _
                    rw [CStarMatrix.smul_apply]; rfl }
                ‖ofWeakMatrixMap ψ‖
                (fun b ↦
                  (CStarMatrix.norm_entry_le_norm
                    (M := ofWeakMatrixMap ψ b) (i := i) (j := j)).trans
                    ((ofWeakMatrixMap ψ).le_opNorm b)))
              s)
            r).smulRight
            (CStarMatrix.ofMatrix (Matrix.single r s (1 : ℂ)))) := by
  rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Top-left block entry of `CStarAlgebra.diagJoinCP`. -/
@[simp] theorem diagJoinCP_apply_entry_castAdd {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) (b : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagJoinCP φ ψ) b))
      (Fin.castAdd ℓ i) (Fin.castAdd ℓ j) =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ b)) i j := by
  rw [diagJoinCP_apply_entry_raw]
  simp [diagJoinEntryCLM, weakEntryCLM_apply]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Bottom-right block entry of `CStarAlgebra.diagJoinCP`. -/
@[simp] theorem diagJoinCP_apply_entry_natAdd {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) (b : A) (i j : Fin ℓ) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagJoinCP φ ψ) b))
      (Fin.natAdd k i) (Fin.natAdd k j) =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ b)) i j := by
  rw [diagJoinCP_apply_entry_raw]
  simp [diagJoinEntryCLM, weakEntryCLM_apply]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Top-right off-diagonal entry of `CStarAlgebra.diagJoinCP`. -/
@[simp] theorem diagJoinCP_apply_entry_castAdd_natAdd {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) (b : A) (i : Fin k) (j : Fin ℓ) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagJoinCP φ ψ) b))
      (Fin.castAdd ℓ i) (Fin.natAdd k j) = 0 := by
  rw [diagJoinCP_apply_entry_raw]
  simp [diagJoinEntryCLM]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Bottom-left off-diagonal entry of `CStarAlgebra.diagJoinCP`. -/
@[simp] theorem diagJoinCP_apply_entry_natAdd_castAdd {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) (b : A) (i : Fin ℓ) (j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagJoinCP φ ψ) b))
      (Fin.natAdd k i) (Fin.castAdd ℓ j) = 0 := by
  rw [diagJoinCP_apply_entry_raw]
  simp [diagJoinEntryCLM]

private abbrev DirectSumSpace (H₁ H₂ : Type u) :=
  WithLp 2 (H₁ × H₂)

private def directSumVec {H₁ H₂ : Type u} (x₁ : H₁) (x₂ : H₂) : DirectSumSpace H₁ H₂ :=
  WithLp.toLp 2 (x₁, x₂)

private lemma directSum_inner {H₁ H₂ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (x y : DirectSumSpace H₁ H₂) :
    ⟪x, y⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; rfl

private noncomputable def directSumRep {H₁ H₂ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    A →⋆ₐ[ℂ] (DirectSumSpace H₁ H₂ →L[ℂ] DirectSumSpace H₁ H₂) where
  toFun a :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ directSumVec (π₁ a z.fst) (π₂ a z.snd)
        map_add' := fun z₁ z₂ ↦ congrArg (WithLp.toLp 2) (Prod.ext
          (map_add (π₁ a) z₁.fst z₂.fst)
          (map_add (π₂ a) z₁.snd z₂.snd))
        map_smul' := fun c z ↦ congrArg (WithLp.toLp 2) (Prod.ext
          (map_smul (π₁ a) c z.fst)
          (map_smul (π₂ a) c z.snd)) }
      (max ‖π₁ a‖ ‖π₂ a‖)
      (fun z ↦ by
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        have hsq : ‖π₁ a z.fst‖ ^ 2 + ‖π₂ a z.snd‖ ^ 2 ≤
            (max ‖π₁ a‖ ‖π₂ a‖) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
          have h1 : ‖π₁ a z.fst‖ ^ 2 ≤ (max ‖π₁ a‖ ‖π₂ a‖) ^ 2 * ‖z.fst‖ ^ 2 := by
            have hle : ‖π₁ a z.fst‖ ≤ max ‖π₁ a‖ ‖π₂ a‖ * ‖z.fst‖ :=
              ((π₁ a).le_opNorm z.fst).trans
                (mul_le_mul_of_nonneg_right (le_max_left ‖π₁ a‖ ‖π₂ a‖) (norm_nonneg _))
            have hnonneg : 0 ≤ max ‖π₁ a‖ ‖π₂ a‖ * ‖z.fst‖ :=
              mul_nonneg (le_max_of_le_left (norm_nonneg (π₁ a))) (norm_nonneg z.fst)
            nlinarith [norm_nonneg (π₁ a z.fst)]
          have h2 : ‖π₂ a z.snd‖ ^ 2 ≤ (max ‖π₁ a‖ ‖π₂ a‖) ^ 2 * ‖z.snd‖ ^ 2 := by
            have hle : ‖π₂ a z.snd‖ ≤ max ‖π₁ a‖ ‖π₂ a‖ * ‖z.snd‖ :=
              ((π₂ a).le_opNorm z.snd).trans
                (mul_le_mul_of_nonneg_right (le_max_right ‖π₁ a‖ ‖π₂ a‖) (norm_nonneg _))
            have hnonneg : 0 ≤ max ‖π₁ a‖ ‖π₂ a‖ * ‖z.snd‖ :=
              mul_nonneg (le_max_of_le_left (norm_nonneg (π₁ a))) (norm_nonneg z.snd)
            nlinarith [norm_nonneg (π₂ a z.snd)]
          linarith
        calc Real.sqrt (‖π₁ a z.fst‖ ^ 2 + ‖π₂ a z.snd‖ ^ 2)
            ≤ Real.sqrt ((max ‖π₁ a‖ ‖π₂ a‖) ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)) :=
              Real.sqrt_le_sqrt hsq
          _ = max ‖π₁ a‖ ‖π₂ a‖ * Real.sqrt (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _),
                Real.sqrt_sq (le_max_of_le_left (norm_nonneg _))])
  map_one' := ContinuousLinearMap.ext fun z ↦ Iff.mpr (WithLp.ext_iff 2) (Prod.ext
    (ContinuousLinearMap.ext_iff.mp (map_one π₁) z.fst)
    (ContinuousLinearMap.ext_iff.mp (map_one π₂) z.snd))
  map_mul' a₁ a₂ := ContinuousLinearMap.ext fun z ↦ Iff.mpr (WithLp.ext_iff 2) (Prod.ext
    (ContinuousLinearMap.ext_iff.mp (map_mul π₁ a₁ a₂) z.fst)
    (ContinuousLinearMap.ext_iff.mp (map_mul π₂ a₁ a₂) z.snd))
  map_zero' := ContinuousLinearMap.ext fun z ↦ Iff.mpr (WithLp.ext_iff 2) (Prod.ext
    (ContinuousLinearMap.ext_iff.mp (map_zero π₁) z.fst)
    (ContinuousLinearMap.ext_iff.mp (map_zero π₂) z.snd))
  map_add' a₁ a₂ := ContinuousLinearMap.ext fun z ↦ Iff.mpr (WithLp.ext_iff 2) (Prod.ext
    (ContinuousLinearMap.ext_iff.mp (map_add π₁ a₁ a₂) z.fst)
    (ContinuousLinearMap.ext_iff.mp (map_add π₂ a₁ a₂) z.snd))
  commutes' c := ContinuousLinearMap.ext fun z ↦ Iff.mpr (WithLp.ext_iff 2) (Prod.ext
    (by
      change π₁ (algebraMap ℂ A c) z.fst = c • z.fst
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl)
    (by
      change π₂ (algebraMap ℂ A c) z.snd = c • z.snd
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl))
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [directSum_inner, directSum_inner]
    have h1 : ⟪π₁ (star a) x.fst, y.fst⟫_ℂ = ⟪x.fst, π₁ a y.fst⟫_ℂ := by
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have h2 : ⟪π₂ (star a) x.snd, y.snd⟫_ℂ = ⟪x.snd, π₂ a y.snd⟫_ℂ := by
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    change ⟪π₁ (star a) x.fst, y.fst⟫_ℂ + ⟪π₂ (star a) x.snd, y.snd⟫_ℂ =
      ⟪x.fst, π₁ a y.fst⟫_ℂ + ⟪x.snd, π₂ a y.snd⟫_ℂ
    rw [h1, h2]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma directSumRep_fst {H₁ H₂ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (a : A) (z : DirectSumSpace H₁ H₂) :
    (directSumRep π₁ π₂ a z).fst = π₁ a z.fst := rfl

omit [PartialOrder A] [StarOrderedRing A] in
private lemma directSumRep_snd {H₁ H₂ : Type u} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (a : A) (z : DirectSumSpace H₁ H₂) :
    (directSumRep π₁ π₂ a z).snd = π₂ a z.snd := rfl

/-- The block-diagonal joining `CStarAlgebra.diagJoinCP` preserves `cpCone`. -/
theorem diagJoinCP_mem_cpCone {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    diagJoinCP φ ψ ∈ cpCone A (k + ℓ) := by
  let H₁ := minDilationSpace hφ
  let H₂ := minDilationSpace hψ
  let π := directSumRep (minDilationRep hφ) (minDilationRep hψ)
  let leftVec : Fin k → DirectSumSpace H₁ H₂ := fun i ↦
    directSumVec (minDilationTuple hφ i) (0 : H₂)
  let rightVec : Fin ℓ → DirectSumSpace H₁ H₂ := fun j ↦
    directSumVec (0 : H₁) (minDilationTuple hψ j)
  let v : PiLp 2 (fun _ : Fin (k + ℓ) ↦ DirectSumSpace H₁ H₂) :=
    WithLp.toLp 2 (Fin.addCases leftVec rightVec)
  have hrep : repType π v = diagJoinCP φ ψ := by
    apply weakMatrixMap_ext; intro a r s
    refine Fin.addCases ?_ ?_ r <;> refine Fin.addCases ?_ ?_ s
    · intro j i
      rw [diagJoinCP_apply_entry_castAdd, repType_apply_entry]
      have hvi : v (Fin.castAdd ℓ i) = leftVec i := by simp [v]
      have hvj : v (Fin.castAdd ℓ j) = leftVec j := by simp [v]
      rw [hvi, hvj, directSum_inner, directSumRep_fst, directSumRep_snd]
      have h1 : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j =
          ⟪minDilationTuple hφ i, minDilationRep hφ a (minDilationTuple hφ j)⟫_ℂ := by
        have he := congrArg (fun η : WeakMatrixMap A k ↦
          (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) i j) (repType_minDilation hφ)
        simpa [repType_apply_entry] using he.symm
      rw [h1]
      change ⟪minDilationTuple hφ i, minDilationRep hφ a (minDilationTuple hφ j)⟫_ℂ +
          ⟪(0 : H₂), minDilationRep hψ a (0 : H₂)⟫_ℂ =
        ⟪minDilationTuple hφ i, minDilationRep hφ a (minDilationTuple hφ j)⟫_ℂ
      rw [inner_zero_left, add_zero]
    · intro j i
      rw [diagJoinCP_apply_entry_castAdd_natAdd, repType_apply_entry]
      have hvi : v (Fin.castAdd ℓ i) = leftVec i := by simp [v]
      have hvj : v (Fin.natAdd k j) = rightVec j := by simp [v]
      rw [hvi, hvj, directSum_inner, directSumRep_fst, directSumRep_snd]
      change ⟪minDilationTuple hφ i, minDilationRep hφ a (0 : H₁)⟫_ℂ +
          ⟪(0 : H₂), minDilationRep hψ a (minDilationTuple hψ j)⟫_ℂ = 0
      rw [map_zero, inner_zero_right, inner_zero_left, add_zero]
    · intro j i
      rw [diagJoinCP_apply_entry_natAdd_castAdd, repType_apply_entry]
      have hvi : v (Fin.natAdd k i) = rightVec i := by simp [v]
      have hvj : v (Fin.castAdd ℓ j) = leftVec j := by simp [v]
      rw [hvi, hvj, directSum_inner, directSumRep_fst, directSumRep_snd]
      change ⟪(0 : H₁), minDilationRep hφ a (minDilationTuple hφ j)⟫_ℂ +
          ⟪minDilationTuple hψ i, minDilationRep hψ a (0 : H₂)⟫_ℂ = 0
      rw [map_zero, inner_zero_left, inner_zero_right, add_zero]
    · intro j i
      rw [diagJoinCP_apply_entry_natAdd, repType_apply_entry]
      have hvi : v (Fin.natAdd k i) = rightVec i := by simp [v]
      have hvj : v (Fin.natAdd k j) = rightVec j := by simp [v]
      rw [hvi, hvj, directSum_inner, directSumRep_fst, directSumRep_snd]
      have h2 : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ a)) i j =
          ⟪minDilationTuple hψ i, minDilationRep hψ a (minDilationTuple hψ j)⟫_ℂ := by
        have he := congrArg (fun η : WeakMatrixMap A ℓ ↦
          (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) i j) (repType_minDilation hψ)
        simpa [repType_apply_entry] using he.symm
      rw [h2]
      change ⟪(0 : H₁), minDilationRep hφ a (0 : H₁)⟫_ℂ +
          ⟪minDilationTuple hψ i, minDilationRep hψ a (minDilationTuple hψ j)⟫_ℂ =
        ⟪minDilationTuple hψ i, minDilationRep hψ a (minDilationTuple hψ j)⟫_ℂ
      rw [inner_zero_left, zero_add]
  rw [← hrep]
  exact repType_mem_cpCone π v

/-- The block-diagonal joining `CStarAlgebra.diagJoinCP` preserves `ucpSpace`. -/
theorem diagJoinCP_mem_ucpSpace {k ℓ : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ ucpSpace A ℓ) :
    diagJoinCP φ ψ ∈ ucpSpace A (k + ℓ) := by
  rw [mem_ucpSpace_iff] at hφ hψ ⊢
  refine ⟨diagJoinCP_mem_cpCone hφ.1 hψ.1, ?_⟩
  ext r s
  change (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagJoinCP φ ψ) 1)) r s =
    (1 : CStarMatrix (Fin (k + ℓ)) (Fin (k + ℓ)) ℂ) r s
  refine Fin.addCases ?_ ?_ r <;> refine Fin.addCases ?_ ?_ s
  · intro j i
    rw [diagJoinCP_apply_entry_castAdd]
    have h1 := congrArg (fun M : CStarMatrix (Fin k) (Fin k) ℂ ↦
      CStarMatrix.ofMatrix.symm M i j) hφ.2
    simpa [CStarMatrix.one_apply] using h1
  · intro j i
    rw [diagJoinCP_apply_entry_castAdd_natAdd, CStarMatrix.one_apply]
    have hne : Fin.castAdd ℓ i ≠ Fin.natAdd k j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · intro j i
    rw [diagJoinCP_apply_entry_natAdd_castAdd, CStarMatrix.one_apply]
    have hne : Fin.natAdd k i ≠ Fin.castAdd ℓ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · intro j i
    rw [diagJoinCP_apply_entry_natAdd]
    have h2 := congrArg (fun M : CStarMatrix (Fin ℓ) (Fin ℓ) ℂ ↦
      CStarMatrix.ofMatrix.symm M i j) hψ.2
    simpa [CStarMatrix.one_apply] using h2

private noncomputable def leftEmbedMatrix (k ℓ : ℕ) : Matrix (Fin k) (Fin (k + ℓ)) A := by
  classical
  exact Matrix.of fun i r ↦ if r = Fin.castAdd ℓ i then (1 : A) else 0

private noncomputable def rightEmbedMatrix (k ℓ : ℕ) : Matrix (Fin ℓ) (Fin (k + ℓ)) A := by
  classical
  exact Matrix.of fun i r ↦ if r = Fin.natAdd k i then (1 : A) else 0

omit [PartialOrder A] [StarOrderedRing A] in
/-- Extraction of the top-left `k × k` block of a map in `WeakMatrixMap A (k + ℓ)`. -/
noncomputable def diagBlockLeft {k ℓ : ℕ} (θ : WeakMatrixMap A (k + ℓ)) : WeakMatrixMap A k :=
  matrixConjCP (leftEmbedMatrix k ℓ) θ

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `CStarAlgebra.diagBlockLeft`. -/
theorem diagBlockLeft_def {k ℓ : ℕ} (θ : WeakMatrixMap A (k + ℓ)) :
    diagBlockLeft θ =
      matrixConjCP
        (by classical exact Matrix.of fun i r ↦ if r = Fin.castAdd ℓ i then (1 : A) else 0)
        θ := by
  unfold diagBlockLeft leftEmbedMatrix
  congr 1

omit [PartialOrder A] [StarOrderedRing A] in
/-- Extraction of the bottom-right `ℓ × ℓ` block of a map in `WeakMatrixMap A (k + ℓ)`. -/
noncomputable def diagBlockRight {k ℓ : ℕ} (θ : WeakMatrixMap A (k + ℓ)) : WeakMatrixMap A ℓ :=
  matrixConjCP (rightEmbedMatrix k ℓ) θ

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `CStarAlgebra.diagBlockRight`. -/
theorem diagBlockRight_def {k ℓ : ℕ} (θ : WeakMatrixMap A (k + ℓ)) :
    diagBlockRight θ =
      matrixConjCP
        (by classical exact Matrix.of fun i r ↦ if r = Fin.natAdd k i then (1 : A) else 0)
        θ := by
  unfold diagBlockRight rightEmbedMatrix
  congr 1

omit [PartialOrder A] [StarOrderedRing A] in
/-- Entrywise evaluation of `CStarAlgebra.diagBlockLeft`. -/
@[simp] theorem diagBlockLeft_apply_entry {k ℓ : ℕ} (θ : WeakMatrixMap A (k + ℓ))
    (b : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagBlockLeft θ) b)) i j =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ b))
        (Fin.castAdd ℓ i) (Fin.castAdd ℓ j) := by
  classical
  rw [diagBlockLeft, matrixConjCP_apply_entry, Finset.sum_eq_single (Fin.castAdd ℓ i)]
  · rw [Finset.sum_eq_single (Fin.castAdd ℓ j)]
    · simp [leftEmbedMatrix]
    · intro s _ hs; simp [leftEmbedMatrix, hs]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · intro r _ hr
    exact Finset.sum_eq_zero fun s _ ↦ by simp [leftEmbedMatrix, hr]
  · intro hi; exact absurd (Finset.mem_univ _) hi

omit [PartialOrder A] [StarOrderedRing A] in
/-- Entrywise evaluation of `CStarAlgebra.diagBlockRight`. -/
@[simp] theorem diagBlockRight_apply_entry {k ℓ : ℕ} (θ : WeakMatrixMap A (k + ℓ))
    (b : A) (i j : Fin ℓ) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (diagBlockRight θ) b)) i j =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ b))
        (Fin.natAdd k i) (Fin.natAdd k j) := by
  classical
  rw [diagBlockRight, matrixConjCP_apply_entry, Finset.sum_eq_single (Fin.natAdd k i)]
  · rw [Finset.sum_eq_single (Fin.natAdd k j)]
    · simp [rightEmbedMatrix]
    · intro s _ hs; simp [rightEmbedMatrix, hs]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · intro r _ hr
    exact Finset.sum_eq_zero fun s _ ↦ by simp [rightEmbedMatrix, hr]
  · intro hi; exact absurd (Finset.mem_univ _) hi

omit [PartialOrder A] [StarOrderedRing A] in
/-- Continuity of `CStarAlgebra.diagBlockLeft` in the weak* topology. -/
theorem continuous_diagBlockLeft (k ℓ : ℕ) :
    Continuous (diagBlockLeft (A := A) (k := k) (ℓ := ℓ)) :=
  continuous_matrixConjCP (leftEmbedMatrix k ℓ)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Continuity of `CStarAlgebra.diagBlockRight` in the weak* topology. -/
theorem continuous_diagBlockRight (k ℓ : ℕ) :
    Continuous (diagBlockRight (A := A) (k := k) (ℓ := ℓ)) :=
  continuous_matrixConjCP (rightEmbedMatrix k ℓ)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Left block projection of `CStarAlgebra.diagJoinCP` recovers the left summand. -/
@[simp] theorem diagBlockLeft_diagJoinCP {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) :
    diagBlockLeft (diagJoinCP φ ψ) = φ := by
  apply weakMatrixMap_ext; intro b i j
  rw [diagBlockLeft_apply_entry, diagJoinCP_apply_entry_castAdd]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Right block projection of `CStarAlgebra.diagJoinCP` recovers the right summand. -/
@[simp] theorem diagBlockRight_diagJoinCP {k ℓ : ℕ} (φ : WeakMatrixMap A k)
    (ψ : WeakMatrixMap A ℓ) :
    diagBlockRight (diagJoinCP φ ψ) = ψ := by
  apply weakMatrixMap_ext; intro b i j
  rw [diagBlockRight_apply_entry, diagJoinCP_apply_entry_natAdd]

/-- `CStarAlgebra.diagBlockLeft` preserves the completely positive cone. -/
theorem diagBlockLeft_mem_cpCone {k ℓ : ℕ} {θ : WeakMatrixMap A (k + ℓ)}
    (hθ : θ ∈ cpCone A (k + ℓ)) :
    diagBlockLeft θ ∈ cpCone A k :=
  matrixConjCP_mem_cpCone (leftEmbedMatrix k ℓ) hθ

/-- `CStarAlgebra.diagBlockRight` preserves the completely positive cone. -/
theorem diagBlockRight_mem_cpCone {k ℓ : ℕ} {θ : WeakMatrixMap A (k + ℓ)}
    (hθ : θ ∈ cpCone A (k + ℓ)) :
    diagBlockRight θ ∈ cpCone A ℓ :=
  matrixConjCP_mem_cpCone (rightEmbedMatrix k ℓ) hθ

end DiagJoining

end CStarAlgebra
