module

public import PaperLib.Analysis.CStarAlgebra.MatrixRadonNikodym
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Lebesgue Decomposition for Matrix-Valued Completely Positive Maps

This module develops the Lebesgue decomposition of matrix-valued completely positive maps
`φ ∈ cpCone A k` with respect to a reference map `ψ ∈ cpCone A ℓ` on a separable unital complex
$C^*$-algebra `A`:

* `CStarAlgebra.cpLebesgueAC` and `CStarAlgebra.cpLebesgueSing`: the absolutely continuous and
  singular components obtained by compressing the canonical minimal dilation of `φ` with the
  central Lebesgue projection of `(minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)`;
* `CStarAlgebra.cpLebesgue_decomp_unique` and `CStarAlgebra.existsUnique_cpLebesgue_decomp`:
  existence and uniqueness of the decomposition `φ = φ_ac + φ_s` with `φ_ac ≪ ψ` and `φ_s ⊥ ψ`;
* `CStarAlgebra.posLinearMapToWeakMatrixMap1` and `CStarAlgebra.pairing_cpLebesgue_decomp`:
  compatibility of the matrix completely positive Lebesgue decomposition with the matrix pairing
  functional and the unnormalized matrix trace functional `ω ⊗ Tr_k`;
* `CStarAlgebra.exists_nontrivial_cpLebesgue_decomp`: an explicit example on `ℂ × ℂ` showing
  that both components are simultaneously nonzero.

## Main declarations

* `CStarAlgebra.cpLebesgueAC`, `CStarAlgebra.cpLebesgueSing`,
  `CStarAlgebra.cpLebesgueAC_mem_cpCone`, `CStarAlgebra.cpLebesgueSing_mem_cpCone`,
  `CStarAlgebra.cpLebesgueAC_add_cpLebesgueSing`, `CStarAlgebra.cpAbsCont_cpLebesgueAC`,
  `CStarAlgebra.cpSingular_cpLebesgueSing`: construction and properties of the Lebesgue components.
* `CStarAlgebra.cpLebesgue_decomp_unique`, `CStarAlgebra.existsUnique_cpLebesgue_decomp`:
  existence and uniqueness of the Lebesgue decomposition in `cpCone A k`.
* `CStarAlgebra.posLinearMapToWeakMatrixMap1`,
  `CStarAlgebra.posLinearMapToWeakMatrixMap1_mem_cpCone`,
  `CStarAlgebra.posLinearMapToWeakMatrixMap1_mem_ucpSpace`,
  `CStarAlgebra.minDilationRep_posLinearMapToWeakMatrixMap1_repEquiv`,
  `CStarAlgebra.pairing_cpLebesgue_decomp`, `CStarAlgebra.pairing_cpLebesgueAC_eq`,
  `CStarAlgebra.pairing_cpLebesgueSing_eq`: compatibility with pairing and unnormalized trace.
* `CStarAlgebra.exists_nontrivial_cpLebesgue_decomp`: nontrivial example on `ℂ × ℂ`.
-/

open scoped ComplexOrder InnerProductSpace Matrix

public section

namespace CStarAlgebra

universe u v

/-! ### Section 1: Lebesgue Decomposition of Matrix Completely Positive Maps -/

section LebesgueDecomp

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma repEquiv_subrep_cyclicSubmodule_of_repType_eq {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (hrep : repType π v = φ) :
    have := (π.cyclicSubmodule_isClosed (Set.range v.ofLp)).completeSpace_coe
    StarAlgHom.RepEquiv (minDilationRep hφ)
      (π.subrep (π.cyclicSubmodule (Set.range v.ofLp))
        (π.cyclicSubmodule_isInvariant (Set.range v.ofLp))) := by
  let S : Set H := Set.range v.ofLp
  let M : Submodule ℂ H := π.cyclicSubmodule S
  have hMc : IsClosed (M : Set H) := π.cyclicSubmodule_isClosed S
  have : CompleteSpace M := hMc.completeSpace_coe
  have hMinv : π.IsInvariant M := π.cyclicSubmodule_isInvariant S
  let v₀ : PiLp 2 (fun _ : Fin k ↦ M) :=
    WithLp.toLp 2 fun i : Fin k ↦ ⟨v i, π.subset_cyclicSubmodule S ⟨i, rfl⟩⟩
  have hrep₀ : repType (π.subrep M hMinv) v₀ = φ := by
    rw [← hrep]
    apply weakMatrixMap_ext; intro a i j
    rw [repType_apply_entry, repType_apply_entry]
    change ⟪(v₀ i : H), (π.subrep M hMinv a (v₀ j) : H)⟫_ℂ = ⟪v i, π a (v j)⟫_ℂ
    rw [StarAlgHom.subrep_apply_coe]
  have hcyc₀ : (π.subrep M hMinv).IsCyclicSet (Set.range v₀.ofLp) := by
    have hsub : ((Subtype.val : M → H) ⁻¹' S) ⊆ Set.range v₀.ofLp := by
      rintro x ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
    have hcycS := π.isCyclicSet_subrep_cyclicSubmodule S
    rw [StarAlgHom.isCyclicSet_iff] at hcycS ⊢
    exact hcycS.mono (Submodule.span_mono (Set.iUnion_mono fun a ↦ Set.image_mono hsub))
  obtain ⟨U, hU, _⟩ := minDilation_unique hφ (π.subrep M hMinv) v₀ hrep₀ hcyc₀
  exact StarAlgHom.repEquiv_iff.mpr ⟨U, hU⟩

omit [PartialOrder A] [StarOrderedRing A] in
private lemma starProjection_eq_zero_of_repDisjoint_subrep {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {K M : Submodule ℂ H}
    (hKc : IsClosed (K : Set H)) (hK : π.IsInvariant K)
    (hMc : IsClosed (M : Set H)) (hM : π.IsInvariant M)
    (hdisj : have := hKc.completeSpace_coe; have := hMc.completeSpace_coe;
      StarAlgHom.RepDisjoint (π.subrep K hK) (π.subrep M hM))
    {x : H} (hx : x ∈ K) :
    have := hMc.completeSpace_coe
    M.starProjection x = 0 := by
  have : CompleteSpace K := hKc.completeSpace_coe
  have : CompleteSpace M := hMc.completeSpace_coe
  let Q : K →L[ℂ] M := M.orthogonalProjectionOnto.comp K.subtypeL
  have hPcomm : M.starProjection ∈ π.toNonUnitalStarAlgHom.commutant :=
    hM.starProjection_mem_commutant
  have hQint : StarAlgHom.IsRepIntertwiner (π.subrep K hK) (π.subrep M hM) Q := by
    rw [StarAlgHom.isRepIntertwiner_iff]; intro a
    refine ContinuousLinearMap.ext fun y ↦ Subtype.ext ?_
    change (M.orthogonalProjectionOnto ((π.subrep K hK a y : K) : H) : H) =
      (π.subrep M hM a (M.orthogonalProjectionOnto (y : H)) : H)
    rw [StarAlgHom.subrep_apply_coe, StarAlgHom.subrep_apply_coe]
    have hcoe : ∀ z : H, (M.orthogonalProjectionOnto z : H) = M.starProjection z := fun _ ↦ rfl
    rw [hcoe, hcoe]
    exact DFunLike.congr_fun ((NonUnitalStarAlgHom.mem_commutant_iff.mp hPcomm) a) (y : H)
  have hQ0 : Q = 0 := (StarAlgHom.repDisjoint_iff_forall_intertwiner_eq_zero.mp hdisj) Q hQint
  have hval : Q ⟨x, hx⟩ = 0 := by rw [hQ0]; rfl
  exact congrArg Subtype.val hval

/-- The absolutely continuous component `φ_ac` in the Lebesgue decomposition of `φ ∈ cpCone A k`
with respect to `ψ ∈ cpCone A ℓ` on a separable unital complex $C^*$-algebra `A`. -/
noncomputable def cpLebesgueAC [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) : WeakMatrixMap A k :=
  have := separableSpace_minDilationSpace hφ
  have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  repType (minDilationRep hφ)
    (StarAlgHom.finDiagOp k
      ((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection
      (minDilationTuple hφ))

/-- Definitional unfolding of `CStarAlgebra.cpLebesgueAC`. -/
theorem cpLebesgueAC_def [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    have := separableSpace_minDilationSpace hφ
    have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
    cpLebesgueAC hφ hψ =
      repType (minDilationRep hφ)
        (StarAlgHom.finDiagOp k
          ((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection
          (minDilationTuple hφ)) := by rfl

/-- Entrywise evaluation of `CStarAlgebra.cpLebesgueAC`. -/
theorem cpLebesgueAC_apply_entry [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) (a : A) (i j : Fin k) :
    have := separableSpace_minDilationSpace hφ
    have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (cpLebesgueAC hφ hψ) a)) i j =
      ⟪((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection
          (minDilationTuple hφ i),
        minDilationRep hφ a
          (((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection
            (minDilationTuple hφ j))⟫_ℂ := by
  have := separableSpace_minDilationSpace hφ
  have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  rw [cpLebesgueAC_def, repType_apply_entry, StarAlgHom.finDiagOp_apply,
    StarAlgHom.finDiagOp_apply]

/-- The singular component `φ_s` in the Lebesgue decomposition of `φ ∈ cpCone A k` with respect to
`ψ ∈ cpCone A ℓ` on a separable unital complex $C^*$-algebra `A`. -/
noncomputable def cpLebesgueSing [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) : WeakMatrixMap A k :=
  have := separableSpace_minDilationSpace hφ
  have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  repType (minDilationRep hφ)
    (StarAlgHom.finDiagOp k
      (1 - ((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection)
      (minDilationTuple hφ))

/-- Definitional unfolding of `CStarAlgebra.cpLebesgueSing`. -/
theorem cpLebesgueSing_def [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    have := separableSpace_minDilationSpace hφ
    have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
    cpLebesgueSing hφ hψ =
      repType (minDilationRep hφ)
        (StarAlgHom.finDiagOp k
          (1 - ((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection)
          (minDilationTuple hφ)) := by rfl

/-- Entrywise evaluation of `CStarAlgebra.cpLebesgueSing`. -/
theorem cpLebesgueSing_apply_entry [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) (a : A) (i j : Fin k) :
    have := separableSpace_minDilationSpace hφ
    have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (cpLebesgueSing hφ hψ) a)) i j =
      ⟪(1 - ((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection)
          (minDilationTuple hφ i),
        minDilationRep hφ a
          ((1 - ((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)).starProjection)
            (minDilationTuple hφ j))⟫_ℂ := by
  have := separableSpace_minDilationSpace hφ
  have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  rw [cpLebesgueSing_def, repType_apply_entry, StarAlgHom.finDiagOp_apply,
    StarAlgHom.finDiagOp_apply]

/-- The absolutely continuous component `cpLebesgueAC hφ hψ` lies in `cpCone A k`. -/
theorem cpLebesgueAC_mem_cpCone [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    cpLebesgueAC hφ hψ ∈ cpCone A k := by
  have := separableSpace_minDilationSpace hφ
  have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  rw [cpLebesgueAC_def]
  exact repType_mem_cpCone _ _

/-- The singular component `cpLebesgueSing hφ hψ` lies in `cpCone A k`. -/
theorem cpLebesgueSing_mem_cpCone [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    cpLebesgueSing hφ hψ ∈ cpCone A k := by
  have := separableSpace_minDilationSpace hφ
  have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  rw [cpLebesgueSing_def]
  exact repType_mem_cpCone _ _

private lemma repType_starProjection_add_one_sub {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (M : Submodule ℂ H) [CompleteSpace M]
    (hPcomm : M.starProjection ∈ π.toNonUnitalStarAlgHom.commutant) :
    repType π (StarAlgHom.finDiagOp k M.starProjection v) +
      repType π (StarAlgHom.finDiagOp k (1 - M.starProjection) v) = repType π v := by
  let P := M.starProjection
  have hPadj : P.adjoint = P := (isSelfAdjoint_starProjection M).adjoint_eq
  have hPidem : P * P = P := M.isIdempotentElem_starProjection.eq
  have hQcomm : 1 - P ∈ π.toNonUnitalStarAlgHom.commutant := sub_mem (one_mem _) hPcomm
  have hQadj : (1 - P).adjoint = 1 - P := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hPadj]
  have hQidem : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPidem]; abel
  apply weakMatrixMap_ext; intro a i j
  have hadd : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap
      (repType π (StarAlgHom.finDiagOp k P v) +
        repType π (StarAlgHom.finDiagOp k (1 - P) v)) a)) i j =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (repType π (StarAlgHom.finDiagOp k P v)) a)) i j +
      (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap (repType π (StarAlgHom.finDiagOp k (1 - P) v)) a)) i j := by
    rw [map_add, add_apply]; rfl
  rw [hadd, repType_apply_entry, repType_apply_entry, repType_apply_entry,
    StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply,
    StarAlgHom.finDiagOp_apply]
  have h1 : ⟪P (v i), π a (P (v j))⟫_ℂ = ⟪v i, π a (P (v j))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hPadj]
    have hca : P * π a = π a * P := (NonUnitalStarAlgHom.mem_commutant_iff.mp hPcomm) a
    have hca_apply := DFunLike.congr_fun hca (P (v j))
    change ⟪v i, (P * π a) (P (v j))⟫_ℂ = _
    rw [hca_apply]
    change ⟪v i, π a ((P * P) (v j))⟫_ℂ = _
    rw [hPidem]
  have h2 : ⟪(1 - P) (v i), π a ((1 - P) (v j))⟫_ℂ = ⟪v i, π a ((1 - P) (v j))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hQadj]
    have hca : (1 - P) * π a = π a * (1 - P) := (NonUnitalStarAlgHom.mem_commutant_iff.mp hQcomm) a
    have hca_apply := DFunLike.congr_fun hca ((1 - P) (v j))
    change ⟪v i, ((1 - P) * π a) ((1 - P) (v j))⟫_ℂ = _
    rw [hca_apply]
    change ⟪v i, π a (((1 - P) * (1 - P)) (v j))⟫_ℂ = _
    rw [hQidem]
  rw [h1, h2, ← inner_add_right, ← map_add]
  have hsum : P (v j) + (1 - P) (v j) = v j := by simp
  rw [hsum]

/-- Additivity of the Lebesgue decomposition: `cpLebesgueAC hφ hψ + cpLebesgueSing hφ hψ = φ`. -/
theorem cpLebesgueAC_add_cpLebesgueSing [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    cpLebesgueAC hφ hψ + cpLebesgueSing hφ hψ = φ := by
  have := separableSpace_minDilationSpace hφ
  have := ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  rw [cpLebesgueAC_def, cpLebesgueSing_def,
    repType_starProjection_add_one_sub (minDilationRep hφ) (minDilationTuple hφ)
      ((minDilationRep hφ).lebesgueSubspace (minDilationRep hψ))
      ((minDilationRep hφ).lebesgueSubspace_starProjection_mem_center (minDilationRep hψ)).2,
    repType_minDilation hφ]

/-- Absolute continuity of the first Lebesgue component: `cpLebesgueAC hφ hψ ≪ ψ`. -/
theorem cpAbsCont_cpLebesgueAC [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    CPAbsCont (cpLebesgueAC_mem_cpCone hφ hψ) hψ := by
  have := separableSpace_minDilationSpace hφ
  let M := (minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)
  have : CompleteSpace M :=
    ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  have hMinv : (minDilationRep hφ).IsInvariant M :=
    (minDilationRep hφ).lebesgueSubspace_isInvariant (minDilationRep hψ)
  let vM : PiLp 2 (fun _ : Fin k ↦ M) :=
    WithLp.toLp 2 fun i : Fin k ↦
      ⟨M.starProjection (minDilationTuple hφ i), Submodule.starProjection_apply_mem M _⟩
  have hrep : repType ((minDilationRep hφ).subrep M hMinv) vM = cpLebesgueAC hφ hψ := by
    apply weakMatrixMap_ext; intro a i j
    rw [repType_apply_entry, cpLebesgueAC_apply_entry]
    change ⟪(vM i : minDilationSpace hφ),
      ((minDilationRep hφ).subrep M hMinv a (vM j) : minDilationSpace hφ)⟫_ℂ = _
    rw [StarAlgHom.subrep_apply_coe]
  rw [cpAbsCont_iff]
  exact (repContained_of_repType_eq (cpLebesgueAC_mem_cpCone hφ hψ)
    ((minDilationRep hφ).subrep M hMinv) vM hrep).trans
    ((minDilationRep hφ).lebesgueSubspace_repContained (minDilationRep hψ))

/-- Singularity of the second Lebesgue component: `cpLebesgueSing hφ hψ ⊥ ψ`. -/
theorem cpSingular_cpLebesgueSing [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    CPSingular (cpLebesgueSing_mem_cpCone hφ hψ) hψ := by
  have := separableSpace_minDilationSpace hφ
  let M := (minDilationRep hφ).lebesgueSubspace (minDilationRep hψ)
  have : CompleteSpace M :=
    ((minDilationRep hφ).lebesgueSubspace_isClosed (minDilationRep hψ)).completeSpace_coe
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  have hMinv : (minDilationRep hφ).IsInvariant M :=
    (minDilationRep hφ).lebesgueSubspace_isInvariant (minDilationRep hψ)
  have horth_mem : ∀ x : minDilationSpace hφ, (1 - M.starProjection) x ∈ Mᗮ := by
    intro x
    rw [Submodule.mem_orthogonal]; intro y hy
    rw [sub_apply, one_apply_eq_self, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_starProjection M).adjoint_eq,
      Submodule.starProjection_eq_self_iff.mpr hy, sub_self]
  let vO : PiLp 2 (fun _ : Fin k ↦ Mᗮ) :=
    WithLp.toLp 2 fun i : Fin k ↦
      ⟨(1 - M.starProjection) (minDilationTuple hφ i), horth_mem (minDilationTuple hφ i)⟩
  have hrep : repType ((minDilationRep hφ).subrep Mᗮ hMinv.orthogonal) vO =
      cpLebesgueSing hφ hψ := by
    apply weakMatrixMap_ext; intro a i j
    rw [repType_apply_entry, cpLebesgueSing_apply_entry]
    change ⟪(vO i : minDilationSpace hφ),
      ((minDilationRep hφ).subrep Mᗮ hMinv.orthogonal a (vO j) : minDilationSpace hφ)⟫_ℂ = _
    rw [StarAlgHom.subrep_apply_coe]
  rw [cpSingular_iff]
  exact StarAlgHom.RepDisjoint.of_repContained_left
    (repContained_of_repType_eq (cpLebesgueSing_mem_cpCone hφ hψ)
      ((minDilationRep hφ).subrep Mᗮ hMinv.orthogonal) vO hrep)
    ((minDilationRep hφ).lebesgueSubspace_orthogonal_repDisjoint (minDilationRep hψ))

/-- Uniqueness of the Lebesgue decomposition in `cpCone A k`: any decomposition `φ₁ + φ₂ = φ`
with `φ₁ ≪ ψ` and `φ₂ ⊥ ψ` coincides with `(cpLebesgueAC hφ hψ, cpLebesgueSing hφ hψ)`. -/
theorem cpLebesgue_decomp_unique [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ φ₁ φ₂ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    (h₁ : φ₁ ∈ cpCone A k) (h₂ : φ₂ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ)
    (hsum : φ₁ + φ₂ = φ) (hac : CPAbsCont h₁ hψ) (hsing : CPSingular h₂ hψ) :
    φ₁ = cpLebesgueAC hφ hψ ∧ φ₂ = cpLebesgueSing hφ hψ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨weakMatrixMap_ext fun _ i _ ↦ Fin.elim0 i, weakMatrixMap_ext fun _ i _ ↦ Fin.elim0 i⟩
  · have := separableSpace_minDilationSpace hφ
    let H := minDilationSpace hφ
    let π := minDilationRep hφ
    let v := minDilationTuple hφ
    let M := π.lebesgueSubspace (minDilationRep hψ)
    have hMc : IsClosed (M : Set H) := π.lebesgueSubspace_isClosed (minDilationRep hψ)
    have : CompleteSpace M := hMc.completeSpace_coe
    have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
    have hMinv : π.IsInvariant M := π.lebesgueSubspace_isInvariant (minDilationRep hψ)
    let P := M.starProjection
    have hPcomm : P ∈ π.toNonUnitalStarAlgHom.commutant :=
      (π.lebesgueSubspace_starProjection_mem_center (minDilationRep hψ)).2
    have hPadj : P.adjoint = P := (isSelfAdjoint_starProjection M).adjoint_eq
    have hle₁ : CPLe φ₁ ((1 : ℝ) • repType π v) := by
      rw [repType_minDilation hφ, one_smul, cpLe_iff, ← hsum, add_sub_cancel_left]; exact h₂
    have hle₂ : CPLe φ₂ ((1 : ℝ) • repType π v) := by
      rw [repType_minDilation hφ, one_smul, cpLe_iff, ← hsum, add_sub_cancel_right]; exact h₁
    obtain ⟨T₁, hT₁comm, hT₁pos, _, hT₁rep⟩ :=
      (cpLe_smul_iff_exists_commutant_sq hk π v (isCyclicSet_minDilation hφ) one_pos φ₁ h₁).mp hle₁
    obtain ⟨T₂, hT₂comm, hT₂pos, _, hT₂rep⟩ :=
      (cpLe_smul_iff_exists_commutant_sq hk π v (isCyclicSet_minDilation hφ) one_pos φ₂ h₂).mp hle₂
    have hT₁adj : T₁.adjoint = T₁ := (IsSelfAdjoint.of_nonneg hT₁pos).adjoint_eq
    have hT₂adj : T₂.adjoint = T₂ := (IsSelfAdjoint.of_nonneg hT₂pos).adjoint_eq
    have hPT₁ : P * T₁ = T₁ := by
      let K₁ := π.cyclicSubmodule (Set.range (StarAlgHom.finDiagOp k T₁ v).ofLp)
      have hK₁c : IsClosed (K₁ : Set H) := π.cyclicSubmodule_isClosed _
      have : CompleteSpace K₁ := hK₁c.completeSpace_coe
      have hK₁inv : π.IsInvariant K₁ := π.cyclicSubmodule_isInvariant _
      have heq₁ : StarAlgHom.RepEquiv (minDilationRep h₁) (π.subrep K₁ hK₁inv) :=
        repEquiv_subrep_cyclicSubmodule_of_repType_eq h₁ π _ hT₁rep
      have hK₁cont : StarAlgHom.RepContained (π.subrep K₁ hK₁inv)
          ((minDilationRep hψ).inflation ℕ) :=
        (StarAlgHom.RepContained.of_repEquiv heq₁.symm).trans ((cpAbsCont_iff h₁ hψ).mp hac)
      have hK₁disj : StarAlgHom.RepDisjoint (π.subrep K₁ hK₁inv)
          (π.subrep Mᗮ hMinv.orthogonal) :=
        StarAlgHom.RepDisjoint.of_repContained_inflation hK₁cont
          (π.lebesgueSubspace_orthogonal_repDisjoint (minDilationRep hψ))
      have hK₁sub : K₁ ≤ M := by
        intro x hx
        have horth0 := starProjection_eq_zero_of_repDisjoint_subrep π hK₁c hK₁inv
          M.isClosed_orthogonal hMinv.orthogonal hK₁disj hx
        have hx_orth_orth : x ∈ Mᗮᗮ := by
          rw [Submodule.mem_orthogonal]; intro y hy
          have h0 : ⟪y, Mᗮ.starProjection x⟫_ℂ = 0 := by rw [horth0, inner_zero_right]
          rwa [← ContinuousLinearMap.adjoint_inner_left,
            (isSelfAdjoint_starProjection Mᗮ).adjoint_eq,
            Submodule.starProjection_eq_self_iff.mpr hy] at h0
        rwa [Submodule.orthogonal_orthogonal] at hx_orth_orth
      let N₁ : Submodule ℂ H := LinearMap.ker (P * T₁ - T₁).toLinearMap
      have hN₁c : IsClosed (N₁ : Set H) :=
        isClosed_singleton.preimage (P * T₁ - T₁).continuous
      have hN₁inv : π.IsInvariant N₁ := by
        rw [StarAlgHom.isInvariant_iff]; intro a x hx
        change (P * T₁ - T₁) (π a x) = 0
        have hcomm : P * T₁ - T₁ ∈ π.toNonUnitalStarAlgHom.commutant :=
          sub_mem (mul_mem hPcomm hT₁comm) hT₁comm
        have hc : (P * T₁ - T₁) * π a = π a * (P * T₁ - T₁) :=
          (NonUnitalStarAlgHom.mem_commutant_iff.mp hcomm) a
        have hc_apply := DFunLike.congr_fun hc x
        change (P * T₁ - T₁) (π a x) = π a ((P * T₁ - T₁) x) at hc_apply
        rw [hc_apply, show (P * T₁ - T₁) x = 0 from hx, map_zero]
      have hN₁range : Set.range v.ofLp ⊆ (N₁ : Set H) := by
        rintro _ ⟨i, rfl⟩
        change (P * T₁ - T₁) (v i) = 0
        have hmem : T₁ (v i) ∈ M := hK₁sub (π.subset_cyclicSubmodule _ ⟨i, by simp⟩)
        change P (T₁ (v i)) - T₁ (v i) = 0
        rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
      have hN₁top : N₁ = ⊤ :=
        (StarAlgHom.isCyclicSet_iff_forall_invariant π _).mp (isCyclicSet_minDilation hφ)
          N₁ hN₁c hN₁inv hN₁range
      ext x
      have hx : x ∈ N₁ := by rw [hN₁top]; exact Submodule.mem_top
      exact sub_eq_zero.mp hx
    have hPT₂ : P * T₂ = 0 := by
      let K₂ := π.cyclicSubmodule (Set.range (StarAlgHom.finDiagOp k T₂ v).ofLp)
      have hK₂c : IsClosed (K₂ : Set H) := π.cyclicSubmodule_isClosed _
      have : CompleteSpace K₂ := hK₂c.completeSpace_coe
      have hK₂inv : π.IsInvariant K₂ := π.cyclicSubmodule_isInvariant _
      have heq₂ : StarAlgHom.RepEquiv (minDilationRep h₂) (π.subrep K₂ hK₂inv) :=
        repEquiv_subrep_cyclicSubmodule_of_repType_eq h₂ π _ hT₂rep
      have hK₂disjψ : StarAlgHom.RepDisjoint (π.subrep K₂ hK₂inv) (minDilationRep hψ) :=
        StarAlgHom.RepDisjoint.of_repContained_left
          (StarAlgHom.RepContained.of_repEquiv heq₂.symm) ((cpSingular_iff h₂ hψ).mp hsing)
      have hK₂disjM : StarAlgHom.RepDisjoint (π.subrep K₂ hK₂inv) (π.subrep M hMinv) :=
        (StarAlgHom.RepDisjoint.of_repContained_inflation
          (π.lebesgueSubspace_repContained (minDilationRep hψ)) hK₂disjψ).symm
      let N₂ : Submodule ℂ H := LinearMap.ker (P * T₂).toLinearMap
      have hN₂c : IsClosed (N₂ : Set H) := isClosed_singleton.preimage (P * T₂).continuous
      have hN₂inv : π.IsInvariant N₂ := by
        rw [StarAlgHom.isInvariant_iff]; intro a x hx
        change (P * T₂) (π a x) = 0
        have hcomm : P * T₂ ∈ π.toNonUnitalStarAlgHom.commutant := mul_mem hPcomm hT₂comm
        have hc : (P * T₂) * π a = π a * (P * T₂) :=
          (NonUnitalStarAlgHom.mem_commutant_iff.mp hcomm) a
        have hc_apply := DFunLike.congr_fun hc x
        change (P * T₂) (π a x) = π a ((P * T₂) x) at hc_apply
        rw [hc_apply, show (P * T₂) x = 0 from hx, map_zero]
      have hN₂range : Set.range v.ofLp ⊆ (N₂ : Set H) := by
        rintro _ ⟨i, rfl⟩
        change P (T₂ (v i)) = 0
        exact starProjection_eq_zero_of_repDisjoint_subrep π hK₂c hK₂inv hMc hMinv hK₂disjM
          (π.subset_cyclicSubmodule _ ⟨i, by simp⟩)
      have hN₂top : N₂ = ⊤ :=
        (StarAlgHom.isCyclicSet_iff_forall_invariant π _).mp (isCyclicSet_minDilation hφ)
          N₂ hN₂c hN₂inv hN₂range
      ext x
      have hx : x ∈ N₂ := by rw [hN₂top]; exact Submodule.mem_top
      exact hx
    have hT₁P : T₁ * P = T₁ := by
      have hadj := congrArg ContinuousLinearMap.adjoint hPT₁
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, hT₁adj, hPadj] at hadj
      exact hadj
    have hT₁T₂ : T₁ * T₂ = 0 := by rw [← hT₁P, mul_assoc, hPT₂, mul_zero]
    have hT₂T₁ : T₂ * T₁ = 0 := by
      have hadj := congrArg ContinuousLinearMap.adjoint hT₁T₂
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, hT₂adj, hT₁adj, map_zero] at hadj
      exact hadj
    have hrep_sum : repType π (StarAlgHom.finDiagOp k (T₁ + T₂) v) =
        repType π (StarAlgHom.finDiagOp k 1 v) := by
      have hπv : repType π v = φ := repType_minDilation hφ
      rw [StarAlgHom.finDiagOp_one, one_apply_eq_self]
      calc repType π (StarAlgHom.finDiagOp k (T₁ + T₂) v)
          = repType π (StarAlgHom.finDiagOp k T₁ v) +
              repType π (StarAlgHom.finDiagOp k T₂ v) := by
            apply weakMatrixMap_ext; intro a i j
            have hadd : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap
                (repType π (StarAlgHom.finDiagOp k T₁ v) +
                  repType π (StarAlgHom.finDiagOp k T₂ v)) a)) i j =
                (CStarMatrix.ofMatrix.symm
                  (ofWeakMatrixMap (repType π (StarAlgHom.finDiagOp k T₁ v)) a)) i j +
                (CStarMatrix.ofMatrix.symm
                  (ofWeakMatrixMap (repType π (StarAlgHom.finDiagOp k T₂ v)) a)) i j := by
              rw [map_add, add_apply]; rfl
            rw [hadd, repType_apply_entry, repType_apply_entry, repType_apply_entry,
              StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply,
              StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply, StarAlgHom.finDiagOp_apply]
            simp only [add_apply, map_add, inner_add_left, inner_add_right]
            have hcross₁ : ⟪T₁ (v i), π a (T₂ (v j))⟫_ℂ = 0 := by
              rw [← ContinuousLinearMap.adjoint_inner_right, hT₁adj]
              have hc : T₁ * π a = π a * T₁ := (NonUnitalStarAlgHom.mem_commutant_iff.mp hT₁comm) a
              have hc_apply := DFunLike.congr_fun hc (T₂ (v j))
              change (T₁ * π a) (T₂ (v j)) = π a ((T₁ * T₂) (v j)) at hc_apply
              change ⟪v i, (T₁ * π a) (T₂ (v j))⟫_ℂ = 0
              rw [hc_apply, hT₁T₂, zero_apply, map_zero, inner_zero_right]
            have hcross₂ : ⟪T₂ (v i), π a (T₁ (v j))⟫_ℂ = 0 := by
              rw [← ContinuousLinearMap.adjoint_inner_right, hT₂adj]
              have hc : T₂ * π a = π a * T₂ := (NonUnitalStarAlgHom.mem_commutant_iff.mp hT₂comm) a
              have hc_apply := DFunLike.congr_fun hc (T₁ (v j))
              change (T₂ * π a) (T₁ (v j)) = π a ((T₂ * T₁) (v j)) at hc_apply
              change ⟪v i, (T₂ * π a) (T₁ (v j))⟫_ℂ = 0
              rw [hc_apply, hT₂T₁, zero_apply, map_zero, inner_zero_right]
            rw [hcross₁, hcross₂, add_zero, zero_add]
        _ = φ₁ + φ₂ := by rw [hT₁rep, hT₂rep]
        _ = φ := hsum
        _ = repType π v := hπv.symm
    have hTsum : T₁ + T₂ = 1 :=
      cpRadonNikodym_unique hk π v (isCyclicSet_minDilation hφ)
        (add_mem hT₁comm hT₂comm) (add_nonneg hT₁pos hT₂pos) (one_mem _) zero_le_one hrep_sum
    have hT₁eq : T₁ = P := by
      calc T₁ = P * T₁ + P * T₂ := by rw [hPT₁, hPT₂, add_zero]
        _ = P * (T₁ + T₂) := (mul_add P T₁ T₂).symm
        _ = P := by rw [hTsum, mul_one]
    have hT₂eq : T₂ = 1 - P := by
      rw [← hTsum, hT₁eq, add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · rw [← hT₁rep, hT₁eq]; exact (cpLebesgueAC_def hφ hψ).symm
    · rw [← hT₂rep, hT₂eq]; exact (cpLebesgueSing_def hφ hψ).symm

/-- Existence and uniqueness of the Lebesgue decomposition for matrix-valued completely positive
maps on a separable unital complex $C^*$-algebra. -/
theorem existsUnique_cpLebesgue_decomp [TopologicalSpace.SeparableSpace A] {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ) :
    ∃! p : WeakMatrixMap A k × WeakMatrixMap A k,
      ∃ (h₁ : p.1 ∈ cpCone A k) (h₂ : p.2 ∈ cpCone A k),
        p.1 + p.2 = φ ∧ CPAbsCont h₁ hψ ∧ CPSingular h₂ hψ := by
  refine ⟨(cpLebesgueAC hφ hψ, cpLebesgueSing hφ hψ),
    ⟨cpLebesgueAC_mem_cpCone hφ hψ, cpLebesgueSing_mem_cpCone hφ hψ,
      cpLebesgueAC_add_cpLebesgueSing hφ hψ, cpAbsCont_cpLebesgueAC hφ hψ,
      cpSingular_cpLebesgueSing hφ hψ⟩, ?_⟩
  rintro ⟨φ₁, φ₂⟩ ⟨h₁, h₂, hsum, hac, hsing⟩
  obtain ⟨e₁, e₂⟩ := cpLebesgue_decomp_unique hφ h₁ h₂ hψ hsum hac hsing
  exact Prod.ext e₁ e₂

end LebesgueDecomp

/-! ### Section 2: Pairing Compatibility and Unnormalized Matrix Trace Functional -/

section PairingCompatibility

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- View a positive linear functional `ω : B →ₚ[ℂ] ℂ` as a `1 × 1` matrix-valued map in
`WeakMatrixMap B 1`. -/
noncomputable def posLinearMapToWeakMatrixMap1 {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ω : B →ₚ[ℂ] ℂ) : WeakMatrixMap B 1 :=
  diagScalarCP 1 (StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass ω : B →L[ℂ] ℂ))

/-- Definitional unfolding of `CStarAlgebra.posLinearMapToWeakMatrixMap1`. -/
theorem posLinearMapToWeakMatrixMap1_def {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ω : B →ₚ[ℂ] ℂ) :
    posLinearMapToWeakMatrixMap1 ω =
      diagScalarCP 1
        (StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass ω : B →L[ℂ] ℂ)) := by rfl

/-- Entrywise evaluation of `CStarAlgebra.posLinearMapToWeakMatrixMap1`. -/
@[simp] theorem posLinearMapToWeakMatrixMap1_apply_entry {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ω : B →ₚ[ℂ] ℂ) (b : B) (i j : Fin 1) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (posLinearMapToWeakMatrixMap1 ω) b)) i j =
      ω b := by
  rw [posLinearMapToWeakMatrixMap1_def, diagScalarCP_apply_entry, Subsingleton.elim i j,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rfl

/-- Every positive linear functional `ω : B →ₚ[ℂ] ℂ` defines a map in `cpCone B 1`. -/
theorem posLinearMapToWeakMatrixMap1_mem_cpCone {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ω : B →ₚ[ℂ] ℂ) :
    posLinearMapToWeakMatrixMap1 ω ∈ cpCone B 1 := by
  rw [posLinearMapToWeakMatrixMap1_def]
  exact diagScalarCP_mem_cpCone (mem_posFunctionalCone_iff.mpr fun b hb ↦ ω.map_nonneg hb)

/-- Every state `ω : B →ₚ[ℂ] ℂ` with `ω 1 = 1` defines a map in `ucpSpace B 1`. -/
theorem posLinearMapToWeakMatrixMap1_mem_ucpSpace {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ω : B →ₚ[ℂ] ℂ) (h1 : ω 1 = 1) :
    posLinearMapToWeakMatrixMap1 ω ∈ ucpSpace B 1 := by
  rw [posLinearMapToWeakMatrixMap1_def]
  exact diagScalarCP_mem_ucpSpace (mem_posFunctionalCone_iff.mpr fun b hb ↦ ω.map_nonneg hb) h1

/-- The minimal dilation representation of `posLinearMapToWeakMatrixMap1 ω` is unitarily
equivalent to the GNS representation `ω.gnsStarAlgHom`. -/
theorem minDilationRep_posLinearMapToWeakMatrixMap1_repEquiv {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (ω : B →ₚ[ℂ] ℂ) :
    StarAlgHom.RepEquiv (minDilationRep (posLinearMapToWeakMatrixMap1_mem_cpCone ω))
      ω.gnsStarAlgHom := by
  let v : PiLp 2 (fun _ : Fin 1 ↦ ω.GNS) := WithLp.toLp 2 (fun _ : Fin 1 ↦ ω.gnsVector)
  have hrep : repType ω.gnsStarAlgHom v = posLinearMapToWeakMatrixMap1 ω := by
    apply weakMatrixMap_ext; intro b i j
    rw [repType_apply_entry, posLinearMapToWeakMatrixMap1_apply_entry]
    have h1 := ω.inner_gnsStarAlgHom_gnsVector 1 b
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at h1
  have hcyc : ω.gnsStarAlgHom.IsCyclicSet (Set.range v.ofLp) := by
    rw [StarAlgHom.isCyclicSet_iff]
    have hsub : Set.range ω.toGNS ⊆
        (Submodule.span ℂ (⋃ b : B, ω.gnsStarAlgHom b '' Set.range v.ofLp) : Set ω.GNS) := by
      rintro _ ⟨b, rfl⟩
      rw [ω.toGNS_apply, ← ω.gnsNonUnitalStarAlgHom_apply_gnsVector b]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨b, ω.gnsVector, ⟨0, rfl⟩, rfl⟩)
    exact ω.denseRange_toGNS.mono hsub
  obtain ⟨U, hU, _⟩ := minDilation_unique (posLinearMapToWeakMatrixMap1_mem_cpCone ω)
    ω.gnsStarAlgHom v hrep hcyc
  exact StarAlgHom.repEquiv_iff.mpr ⟨U, hU⟩

private lemma pairingPosLinearMap_gnsStarAlgHom_repEquiv {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    StarAlgHom.RepEquiv (pairingPosLinearMap hk hφ).gnsStarAlgHom
      ((minDilationRep hφ).matrixRep k) := by
  have hdil := dilation_matrix_dilation hk (minDilationRep hφ) (minDilationTuple hφ)
    (isCyclicSet_minDilation hφ)
  have hfun : pairingPosLinearMap hk hφ =
      pairingPosLinearMap hk (repType_mem_cpCone (minDilationRep hφ) (minDilationTuple hφ)) := by
    ext a
    rw [pairingPosLinearMap_apply, pairingPosLinearMap_apply, repType_minDilation hφ]
  rw [hfun]
  exact hdil.2.2

omit [PartialOrder A] [StarOrderedRing A] in
/-- Separability of the matrix $C^*$-algebra `CStarMatrix (Fin k) (Fin k) A` when `A` is
separable. -/
theorem separableSpace_cstarMatrix [TopologicalSpace.SeparableSpace A] (k : ℕ) :
    TopologicalSpace.SeparableSpace (CStarMatrix (Fin k) (Fin k) A) := by
  let f : (Fin k → Fin k → A) → CStarMatrix (Fin k) (Fin k) A :=
    fun M ↦ CStarMatrix.ofMatrixL (Matrix.of M)
  have hsurj : Function.Surjective f := fun a ↦
    ⟨fun i j ↦ (CStarMatrix.ofMatrixL.symm a) i j, by
      dsimp only [f]
      exact CStarMatrix.ofMatrixL.apply_symm_apply a⟩
  have hcont : Continuous f :=
    (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := A)).continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j).comp (continuous_apply i))
  exact hsurj.denseRange.separableSpace hcont

private lemma posLinearMapToWeakMatrixMap1_add_eq {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {ω₁ ω₂ ω : B →ₚ[ℂ] ℂ}
    (hadd : ∀ b : B, ω₁ b + ω₂ b = ω b) :
    posLinearMapToWeakMatrixMap1 ω₁ + posLinearMapToWeakMatrixMap1 ω₂ =
      posLinearMapToWeakMatrixMap1 ω := by
  apply weakMatrixMap_ext; intro b i j
  have hsum : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap
      (posLinearMapToWeakMatrixMap1 ω₁ + posLinearMapToWeakMatrixMap1 ω₂) b)) i j =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (posLinearMapToWeakMatrixMap1 ω₁) b)) i j +
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (posLinearMapToWeakMatrixMap1 ω₂) b)) i j := by
    rw [map_add, add_apply]; rfl
  rw [hsum, posLinearMapToWeakMatrixMap1_apply_entry, posLinearMapToWeakMatrixMap1_apply_entry,
    posLinearMapToWeakMatrixMap1_apply_entry]
  exact hadd b

/-- Compatibility of the matrix completely positive Lebesgue decomposition with the matrix pairing
functional and the unnormalized matrix trace functional `ω ⊗ Tr_k`. -/
theorem pairing_cpLebesgue_decomp [TopologicalSpace.SeparableSpace A] {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) (ω : A →ₚ[ℂ] ℂ) :
    let hψ := posLinearMapToWeakMatrixMap1_mem_cpCone ω
    let hΩ := posLinearMapToWeakMatrixMap1_mem_cpCone (unnormalizedMatrixTraceFunctional k ω)
    let hac_pair := posLinearMapToWeakMatrixMap1_mem_cpCone
      (pairingPosLinearMap hk (cpLebesgueAC_mem_cpCone hφ hψ))
    let hsing_pair := posLinearMapToWeakMatrixMap1_mem_cpCone
      (pairingPosLinearMap hk (cpLebesgueSing_mem_cpCone hφ hψ))
    CPAbsCont hac_pair hΩ ∧
      CPSingular hsing_pair hΩ ∧
      (∀ a : CStarMatrix (Fin k) (Fin k) A,
        pairingPosLinearMap hk (cpLebesgueAC_mem_cpCone hφ hψ) a +
          pairingPosLinearMap hk (cpLebesgueSing_mem_cpCone hφ hψ) a =
        pairingPosLinearMap hk hφ a) := by
  intro hψ hΩ hac_pair hsing_pair
  have hψ_eq : StarAlgHom.RepEquiv (minDilationRep hψ) ω.gnsStarAlgHom :=
    minDilationRep_posLinearMapToWeakMatrixMap1_repEquiv ω
  have hΩ_eq : StarAlgHom.RepEquiv (minDilationRep hΩ) (ω.gnsStarAlgHom.matrixMultRep k) :=
    (minDilationRep_posLinearMapToWeakMatrixMap1_repEquiv
      (unnormalizedMatrixTraceFunctional k ω)).trans
      (gnsStarAlgHom_unnormalizedMatrixTraceFunctional_repEquiv k ω)
  have hmult_qe : StarAlgHom.QuasiEquiv (ω.gnsStarAlgHom.matrixMultRep k)
      (ω.gnsStarAlgHom.matrixRep k) :=
    StarAlgHom.matrixMultRep_quasiEquiv_matrixRep hk ω.gnsStarAlgHom
  have hac_res : CPAbsCont hac_pair hΩ := by
    rw [cpAbsCont_iff]
    have h1 : StarAlgHom.RepContained (minDilationRep hac_pair)
        ((minDilationRep (cpLebesgueAC_mem_cpCone hφ hψ)).matrixRep k) :=
      StarAlgHom.RepContained.of_repEquiv
        ((minDilationRep_posLinearMapToWeakMatrixMap1_repEquiv _).trans
          (pairingPosLinearMap_gnsStarAlgHom_repEquiv hk (cpLebesgueAC_mem_cpCone hφ hψ)))
    have h2 : StarAlgHom.RepContained (minDilationRep (cpLebesgueAC_mem_cpCone hφ hψ))
        (ω.gnsStarAlgHom.inflation ℕ) :=
      ((cpAbsCont_iff (cpLebesgueAC_mem_cpCone hφ hψ) hψ).mp
        (cpAbsCont_cpLebesgueAC hφ hψ)).trans
        ((StarAlgHom.RepContained.of_repEquiv hψ_eq).inflation ℕ)
    have h3 : StarAlgHom.RepContained
        ((minDilationRep (cpLebesgueAC_mem_cpCone hφ hψ)).matrixRep k)
        ((ω.gnsStarAlgHom.matrixRep k).inflation ℕ) :=
      (h2.matrixRep k).trans
        (StarAlgHom.RepContained.of_repEquiv
          (StarAlgHom.inflation_matrixRep_repEquiv_matrixRep_inflation k ℕ ω.gnsStarAlgHom).symm)
    have h4 : StarAlgHom.RepContained ((ω.gnsStarAlgHom.matrixRep k).inflation ℕ)
        ((minDilationRep hΩ).inflation ℕ) :=
      (((StarAlgHom.quasiEquiv_iff.mp hmult_qe).2.inflation ℕ).trans
        (StarAlgHom.inflation_inflation_nat_repContained _)).trans
        ((StarAlgHom.RepContained.of_repEquiv hΩ_eq.symm).inflation ℕ)
    exact (h1.trans h3).trans h4
  have hsing_res : CPSingular hsing_pair hΩ := by
    rw [cpSingular_iff]
    have h1 : StarAlgHom.RepContained (minDilationRep hsing_pair)
        ((minDilationRep (cpLebesgueSing_mem_cpCone hφ hψ)).matrixRep k) :=
      StarAlgHom.RepContained.of_repEquiv
        ((minDilationRep_posLinearMapToWeakMatrixMap1_repEquiv _).trans
          (pairingPosLinearMap_gnsStarAlgHom_repEquiv hk (cpLebesgueSing_mem_cpCone hφ hψ)))
    have hdisj_base : StarAlgHom.RepDisjoint
        (minDilationRep (cpLebesgueSing_mem_cpCone hφ hψ)) ω.gnsStarAlgHom :=
      StarAlgHom.RepDisjoint.of_repContained_right
        (StarAlgHom.RepContained.of_repEquiv hψ_eq.symm)
        ((cpSingular_iff (cpLebesgueSing_mem_cpCone hφ hψ) hψ).mp
          (cpSingular_cpLebesgueSing hφ hψ))
    have hdisj_mat : StarAlgHom.RepDisjoint
        ((minDilationRep (cpLebesgueSing_mem_cpCone hφ hψ)).matrixRep k)
        (ω.gnsStarAlgHom.matrixRep k) :=
      (StarAlgHom.repDisjoint_matrixRep_iff hk).mpr hdisj_base
    have hΩ_cont : StarAlgHom.RepContained (minDilationRep hΩ)
        ((ω.gnsStarAlgHom.matrixRep k).inflation ℕ) :=
      (StarAlgHom.RepContained.of_repEquiv hΩ_eq).trans (StarAlgHom.quasiEquiv_iff.mp hmult_qe).1
    exact StarAlgHom.RepDisjoint.of_repContained_left h1
      (StarAlgHom.RepDisjoint.of_repContained_right hΩ_cont (hdisj_mat.inflation_right ℕ))
  refine ⟨hac_res, hsing_res, fun a ↦ ?_⟩
  rw [pairingPosLinearMap_apply, pairingPosLinearMap_apply, pairingPosLinearMap_apply]
  have hsum : ofWeakMatrixMap (cpLebesgueAC hφ hψ) + ofWeakMatrixMap (cpLebesgueSing hφ hψ) =
      ofWeakMatrixMap φ := by
    rw [← map_add, cpLebesgueAC_add_cpLebesgueSing hφ hψ]
  rw [← hsum, ← matrixPairingLinearEquiv_apply hk, ← matrixPairingLinearEquiv_apply hk,
    ← matrixPairingLinearEquiv_apply hk, map_add, add_apply]

/-- Identification of the absolutely continuous part of the paired functional with the pairing of
`cpLebesgueAC hφ hψ`. -/
theorem pairing_cpLebesgueAC_eq [TopologicalSpace.SeparableSpace A] {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) (ω : A →ₚ[ℂ] ℂ) :
    have := separableSpace_cstarMatrix (A := A) k
    cpLebesgueAC
        (posLinearMapToWeakMatrixMap1_mem_cpCone (pairingPosLinearMap hk hφ))
        (posLinearMapToWeakMatrixMap1_mem_cpCone (unnormalizedMatrixTraceFunctional k ω)) =
      posLinearMapToWeakMatrixMap1
        (pairingPosLinearMap hk
          (cpLebesgueAC_mem_cpCone hφ (posLinearMapToWeakMatrixMap1_mem_cpCone ω))) := by
  have := separableSpace_cstarMatrix (A := A) k
  obtain ⟨hac, hsing, hadd⟩ := pairing_cpLebesgue_decomp hk hφ ω
  exact (cpLebesgue_decomp_unique _ _ _ _ (posLinearMapToWeakMatrixMap1_add_eq hadd)
    hac hsing).1.symm

/-- Identification of the singular part of the paired functional with the pairing of
`cpLebesgueSing hφ hψ`. -/
theorem pairing_cpLebesgueSing_eq [TopologicalSpace.SeparableSpace A] {k : ℕ} (hk : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) (ω : A →ₚ[ℂ] ℂ) :
    have := separableSpace_cstarMatrix (A := A) k
    cpLebesgueSing
        (posLinearMapToWeakMatrixMap1_mem_cpCone (pairingPosLinearMap hk hφ))
        (posLinearMapToWeakMatrixMap1_mem_cpCone (unnormalizedMatrixTraceFunctional k ω)) =
      posLinearMapToWeakMatrixMap1
        (pairingPosLinearMap hk
          (cpLebesgueSing_mem_cpCone hφ (posLinearMapToWeakMatrixMap1_mem_cpCone ω))) := by
  have := separableSpace_cstarMatrix (A := A) k
  obtain ⟨hac, hsing, hadd⟩ := pairing_cpLebesgue_decomp hk hφ ω
  exact (cpLebesgue_decomp_unique _ _ _ _ (posLinearMapToWeakMatrixMap1_add_eq hadd)
    hac hsing).2.symm

end PairingCompatibility

/-! ### Section 3: Nontrivial Example on `ℂ × ℂ` -/

section Example

private noncomputable def prodFstPosMap : (ℂ × ℂ) →ₚ[ℂ] ℂ where
  toLinearMap := LinearMap.fst ℂ ℂ ℂ
  monotone' _ _ hab := hab.1

private noncomputable def prodSndPosMap : (ℂ × ℂ) →ₚ[ℂ] ℂ where
  toLinearMap := LinearMap.snd ℂ ℂ ℂ
  monotone' _ _ hab := hab.2

private noncomputable def prodCoordRep (b : Bool) : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun p := (if b then p.1 else p.2) • (1 : ℂ →L[ℂ] ℂ)
  map_one' := by cases b <;> simp
  map_mul' p q := by cases b <;> ext <;> simp [mul_comm]
  map_zero' := by cases b <;> simp
  map_add' p q := by cases b <;> simp [add_smul]
  commutes' z := by cases b <;> rfl
  map_star' p := by cases b <;> simp [star_smul]

/-- Nontrivial example of the matrix completely positive Lebesgue decomposition on `ℂ × ℂ`:
decomposing `ω₀ + ω₁` against `ω₀` yields nonzero absolutely continuous part `ω₀` and nonzero
singular part `ω₁`. -/
theorem exists_nontrivial_cpLebesgue_decomp :
    ∃ (φ ψ : WeakMatrixMap (ℂ × ℂ) 1) (hφ : φ ∈ cpCone (ℂ × ℂ) 1) (hψ : ψ ∈ cpCone (ℂ × ℂ) 1),
      cpLebesgueAC hφ hψ ≠ 0 ∧ cpLebesgueSing hφ hψ ≠ 0 := by
  let φ₀ := posLinearMapToWeakMatrixMap1 prodFstPosMap
  let φ₁ := posLinearMapToWeakMatrixMap1 prodSndPosMap
  have hφ₀ : φ₀ ∈ cpCone (ℂ × ℂ) 1 := posLinearMapToWeakMatrixMap1_mem_cpCone prodFstPosMap
  have hφ₁ : φ₁ ∈ cpCone (ℂ × ℂ) 1 := posLinearMapToWeakMatrixMap1_mem_cpCone prodSndPosMap
  let φ := φ₀ + φ₁
  have hφ : φ ∈ cpCone (ℂ × ℂ) 1 := by
    have hmid := convex_cpCone (A := ℂ × ℂ) 1 hφ₀ hφ₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmul : (2 : ℝ) • ((1 / 2 : ℝ) • φ₀ + (1 / 2 : ℝ) • φ₁) = φ₀ + φ₁ := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    change φ₀ + φ₁ ∈ cpCone (ℂ × ℂ) 1
    rw [← hmul]
    rw [mem_cpCone_iff] at hmid ⊢
    rcases hmid with ⟨η, hη⟩
    let η' : (ℂ × ℂ) →CP CStarMatrix (Fin 1) (Fin 1) ℂ :=
      { toLinearMap := (2 : ℂ) • η.toLinearMap
        map_cstarMatrix_nonneg' := fun n M hM ↦ by
          have heq : M.map ((2 : ℂ) • η.toLinearMap) = (2 : ℂ) • (M.map η) := by ext i j; rfl
          rw [heq, CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
          have hsum : ∑ i, ∑ j, star (x i) * ((2 : ℂ) • M.map η) i j * x j =
              (2 : ℝ) • ∑ i, ∑ j, star (x i) * (M.map η) i j * x j := by
            simp only [CStarMatrix.smul_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
            norm_cast
          rw [hsum]
          exact smul_nonneg (by norm_num)
            ((CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (η.map_cstarMatrix_nonneg M hM)) x) }
    refine ⟨η', weakMatrixMap_ext fun x i j ↦ ?_⟩
    rw [← hη, ofWeakMatrixMap_real_smul, ofWeakMatrixMap_toWeakMatrixMap,
      ofWeakMatrixMap_toWeakMatrixMap]
    change CStarMatrix.ofMatrix.symm ((2 : ℂ) • η x) i j =
      CStarMatrix.ofMatrix.symm ((2 : ℝ) • η x) i j
    simp [CStarMatrix.smul_apply]
  have hcyc : ∀ b : Bool, (prodCoordRep b).IsCyclicSet
      (Set.range (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))).ofLp) := by
    intro b
    rw [StarAlgHom.isCyclicSet_iff, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro z
    apply subset_closure
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨(z, z), 1, ⟨0, rfl⟩, ?_⟩)
    cases b <;> simp [prodCoordRep]
  have hrep₀ : repType (prodCoordRep true) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))) = φ₀ := by
    apply weakMatrixMap_ext; intro p i j
    rw [repType_apply_entry, posLinearMapToWeakMatrixMap1_apply_entry]
    simp [prodCoordRep]; rfl
  have hrep₁ : repType (prodCoordRep false) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))) = φ₁ := by
    apply weakMatrixMap_ext; intro p i j
    rw [repType_apply_entry, posLinearMapToWeakMatrixMap1_apply_entry]
    simp [prodCoordRep]; rfl
  obtain ⟨U₀, hU₀, _⟩ := minDilation_unique hφ₀ (prodCoordRep true) _ hrep₀ (hcyc true)
  obtain ⟨U₁, hU₁, _⟩ := minDilation_unique hφ₁ (prodCoordRep false) _ hrep₁ (hcyc false)
  have hdisj_coord : StarAlgHom.RepDisjoint (prodCoordRep false) (prodCoordRep true) := by
    rw [StarAlgHom.repDisjoint_iff_forall_intertwiner_eq_zero]
    intro T hT
    ext
    have h1 := DFunLike.congr_fun ((StarAlgHom.isRepIntertwiner_iff.mp hT) (1, 0)) (1 : ℂ)
    simp [prodCoordRep] at h1
    exact h1.symm
  have hsing : CPSingular hφ₁ hφ₀ := by
    rw [cpSingular_iff]
    exact StarAlgHom.RepDisjoint.of_repContained_left
      (StarAlgHom.RepContained.of_repEquiv (StarAlgHom.repEquiv_iff.mpr ⟨U₁, hU₁⟩))
      (StarAlgHom.RepDisjoint.of_repContained_right
        (StarAlgHom.RepContained.of_repEquiv (StarAlgHom.repEquiv_iff.mpr ⟨U₀, hU₀⟩)) hdisj_coord)
  obtain ⟨e₁, e₂⟩ := cpLebesgue_decomp_unique hφ hφ₀ hφ₁ hφ₀ rfl (cpAbsCont_refl hφ₀) hsing
  refine ⟨φ, φ₀, hφ, hφ₀, ?_, ?_⟩
  · rw [← e₁]; intro h0
    have he := congrArg (fun η : WeakMatrixMap (ℂ × ℂ) 1 ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η (1, 0))) 0 0) h0
    have hzero : (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap (0 : WeakMatrixMap (ℂ × ℂ) 1) (1, 0))) 0 0 = 0 := by
      rw [map_zero, zero_apply]; rfl
    rw [posLinearMapToWeakMatrixMap1_apply_entry, hzero] at he
    exact one_ne_zero he
  · rw [← e₂]; intro h0
    have he := congrArg (fun η : WeakMatrixMap (ℂ × ℂ) 1 ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η (0, 1))) 0 0) h0
    have hzero : (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap (0 : WeakMatrixMap (ℂ × ℂ) 1) (0, 1))) 0 0 = 0 := by
      rw [map_zero, zero_apply]; rfl
    rw [posLinearMapToWeakMatrixMap1_apply_entry, hzero] at he
    exact one_ne_zero he

end Example

end CStarAlgebra
