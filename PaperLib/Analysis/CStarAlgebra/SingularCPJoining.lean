module

public import PaperLib.Analysis.CStarAlgebra.MatrixCPJoining

/-!
# General Stiefel Joinings and Typical Tuples of Singular CP Maps

This module develops tuple concatenation/splitting, general complex Stiefel joinings
`MatrixCPJoining`, weak* neighborhood isolation of `diagJoinCP φ ψ` under mutual singularity
`CPSingular`, and typical-tuple behavior for sums of mutually singular matrix-valued completely
positive maps `WeakMatrixMap A k` on a unital complex $C^*$-algebra `A`:

* `CStarAlgebra.appendTuple`, `CStarAlgebra.leftTuple`, `CStarAlgebra.rightTuple`:
  concatenation and block splitting of tuples in `PiLp 2`;
* `CStarAlgebra.exists_nhds_diagJoinCP_of_cpSingular`,
  `CStarAlgebra.typicalTuples_diagJoinCP_of_cpSingular`,
  `CStarAlgebra.typicalTuples_diagJoinCP_subset`: weak* neighborhood isolation and typical
  tuples for diagonal joinings of mutually singular CP maps;
* `CStarAlgebra.MatrixCPJoining`, `CStarAlgebra.matrixConjCP_transpose_algebraMap_apply`,
  `CStarAlgebra.diagMatrixCPJoining`, `CStarAlgebra.exists_nonempty_matrixCPJoining`,
  `CStarAlgebra.matrixConjCP_transpose_nonreal_unitary_witness`: general complex Stiefel joinings
  of unital completely positive maps;
* `CStarAlgebra.repType_add_of_repType_diagJoinCP`,
  `CStarAlgebra.diagJoinCP_associated_minDilation_add_of_cpSingular`,
  `CStarAlgebra.typicalTuples_add_of_cpSingular`,
  `CStarAlgebra.typicalTuples_add_subset_of_cpSingular`: realization of `φ ⊕ ψ` inside the
  minimal dilation of `φ + ψ` and neighborhood characterization of typical tuples for sums of
  mutually singular CP maps.

All results are proved under standard Lean axioms.

## Main declarations

* `CStarAlgebra.appendTuple`, `CStarAlgebra.leftTuple`, `CStarAlgebra.rightTuple`,
  `CStarAlgebra.exists_nhds_diagJoinCP_of_cpSingular`,
  `CStarAlgebra.typicalTuples_diagJoinCP_of_cpSingular`,
  `CStarAlgebra.typicalTuples_diagJoinCP_subset`: tuple concatenation, diagonal-joining
  isolation, and typical-tuple behavior.
* `CStarAlgebra.MatrixCPJoining`, `CStarAlgebra.matrixConjCP_transpose_algebraMap_apply`,
  `CStarAlgebra.diagMatrixCPJoining`, `CStarAlgebra.exists_nonempty_matrixCPJoining`,
  `CStarAlgebra.matrixConjCP_transpose_nonreal_unitary_witness`: general Stiefel joinings,
  conjugation evaluation, and non-vacuity witnesses.
* `CStarAlgebra.repType_add_of_repType_diagJoinCP`,
  `CStarAlgebra.diagJoinCP_associated_minDilation_add_of_cpSingular`,
  `CStarAlgebra.typicalTuples_add_of_cpSingular`,
  `CStarAlgebra.typicalTuples_add_subset_of_cpSingular`: sums of mutually singular CP maps.
-/

open scoped ComplexOrder InnerProductSpace Matrix Pointwise Topology

public section

namespace CStarAlgebra

universe u v

section DiagIsolation

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma cstarMatrix_sum_apply {ι : Type*} (s : Finset ι) {k : ℕ}
    (f : ι → CStarMatrix (Fin k) (Fin k) ℂ) (r c : Fin k) :
    (∑ x ∈ s, f x) r c = ∑ x ∈ s, (f x) r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CStarMatrix.add_apply, ih]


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


/-- Concatenation of a `k`-tuple and an `ℓ`-tuple into a `(k + ℓ)`-tuple in
`H^{\oplus_2 (k + ℓ)}`. -/
@[expose] def appendTuple {H : Type v} {k ℓ : ℕ}
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (y : PiLp 2 (fun _ : Fin ℓ ↦ H)) :
    PiLp 2 (fun _ : Fin (k + ℓ) ↦ H) :=
  WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp)

/-- Definitional unfolding of `CStarAlgebra.appendTuple`. -/
theorem appendTuple_def {H : Type v} {k ℓ : ℕ}
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (y : PiLp 2 (fun _ : Fin ℓ ↦ H)) :
    appendTuple x y = WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp) := rfl

/-- Left `k`-tuple projection of a `(k + ℓ)`-tuple in `H^{\oplus_2 (k + ℓ)}`. -/
@[expose] def leftTuple {H : Type v} {k ℓ : ℕ}
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) :
    PiLp 2 (fun _ : Fin k ↦ H) :=
  WithLp.toLp 2 (fun i : Fin k ↦ z (Fin.castAdd ℓ i))

/-- Definitional unfolding of `CStarAlgebra.leftTuple`. -/
theorem leftTuple_def {H : Type v} {k ℓ : ℕ}
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) :
    leftTuple z = WithLp.toLp 2 (fun i : Fin k ↦ z (Fin.castAdd ℓ i)) := rfl

/-- Right `ℓ`-tuple projection of a `(k + ℓ)`-tuple in `H^{\oplus_2 (k + ℓ)}`. -/
@[expose] def rightTuple {H : Type v} {k ℓ : ℕ}
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) :
    PiLp 2 (fun _ : Fin ℓ ↦ H) :=
  WithLp.toLp 2 (fun j : Fin ℓ ↦ z (Fin.natAdd k j))

/-- Definitional unfolding of `CStarAlgebra.rightTuple`. -/
theorem rightTuple_def {H : Type v} {k ℓ : ℕ}
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) :
    rightTuple z = WithLp.toLp 2 (fun j : Fin ℓ ↦ z (Fin.natAdd k j)) := rfl

@[simp] theorem appendTuple_castAdd {H : Type v} {k ℓ : ℕ}
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (y : PiLp 2 (fun _ : Fin ℓ ↦ H)) (i : Fin k) :
    appendTuple x y (Fin.castAdd ℓ i) = x i := by
  simp [appendTuple]

@[simp] theorem appendTuple_natAdd {H : Type v} {k ℓ : ℕ}
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (y : PiLp 2 (fun _ : Fin ℓ ↦ H)) (j : Fin ℓ) :
    appendTuple x y (Fin.natAdd k j) = y j := by
  simp [appendTuple]

@[simp] theorem leftTuple_apply {H : Type v} {k ℓ : ℕ}
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) (i : Fin k) :
    leftTuple z i = z (Fin.castAdd ℓ i) := rfl

@[simp] theorem rightTuple_apply {H : Type v} {k ℓ : ℕ}
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) (j : Fin ℓ) :
    rightTuple z j = z (Fin.natAdd k j) := rfl

@[simp] theorem leftTuple_appendTuple {H : Type v} {k ℓ : ℕ}
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (y : PiLp 2 (fun _ : Fin ℓ ↦ H)) :
    leftTuple (appendTuple x y) = x := by
  ext i; simp

@[simp] theorem rightTuple_appendTuple {H : Type v} {k ℓ : ℕ}
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (y : PiLp 2 (fun _ : Fin ℓ ↦ H)) :
    rightTuple (appendTuple x y) = y := by
  ext j; simp

private theorem repType_leftTuple {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k ℓ : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) :
    repType π (leftTuple z) = diagBlockLeft (repType π z) := by
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, diagBlockLeft_apply_entry, repType_apply_entry,
    leftTuple_apply, leftTuple_apply]

private theorem repType_rightTuple {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k ℓ : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)) :
    repType π (rightTuple z) = diagBlockRight (repType π z) := by
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, diagBlockRight_apply_entry, repType_apply_entry,
    rightTuple_apply, rightTuple_apply]

private lemma exists_linearIsometry_repType_eq {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (hrep : repType π v = φ) :
    ∃ V : minDilationSpace hφ →ₗᵢ[ℂ] H,
      (∀ (a : A) (ξ : minDilationSpace hφ), V (minDilationRep hφ a ξ) = π a (V ξ)) ∧
      (∀ i : Fin k, V (minDilationTuple hφ i) = v i) := by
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
      rintro x ⟨i, hi⟩; refine ⟨i, Subtype.ext hi⟩
    have hcycS := π.isCyclicSet_subrep_cyclicSubmodule S
    rw [StarAlgHom.isCyclicSet_iff] at hcycS ⊢
    refine hcycS.mono (Submodule.span_mono (Set.iUnion_mono fun a ↦ Set.image_mono hsub))
  obtain ⟨U, hU, hvU⟩ := minDilation_unique hφ (π.subrep M hMinv) v₀ hrep₀ hcyc₀
  refine ⟨M.subtypeₗᵢ.comp U.toLinearIsometry, ?_, ?_⟩
  · intro a ξ
    change ((U (minDilationRep hφ a ξ) : M) : H) = π a (U ξ : H)
    rw [hU a ξ, StarAlgHom.subrep_apply_coe]
  · intro i
    change ((U (minDilationTuple hφ i) : M) : H) = v i
    rw [hvU i]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma inner_zero_of_repDisjoint_intertwiner {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (hdisj : StarAlgHom.RepDisjoint π₁ π₂)
    (V₁ : H₁ →ₗᵢ[ℂ] H₃) (hV₁ : ∀ (a : A) (ξ : H₁), V₁ (π₁ a ξ) = π₃ a (V₁ ξ))
    (V₂ : H₂ →ₗᵢ[ℂ] H₃) (hV₂ : ∀ (a : A) (ξ : H₂), V₂ (π₂ a ξ) = π₃ a (V₂ ξ))
    (ξ₁ : H₁) (ξ₂ : H₂) :
    ⟪V₁ ξ₁, V₂ ξ₂⟫_ℂ = 0 := by
  let T : H₁ →L[ℂ] H₂ := V₂.toContinuousLinearMap.adjoint.comp V₁.toContinuousLinearMap
  have hT : StarAlgHom.IsRepIntertwiner π₁ π₂ T := by
    rw [StarAlgHom.isRepIntertwiner_iff]; intro a
    ext η; apply ext_inner_left ℂ; intro ζ
    change ⟪ζ, V₂.toContinuousLinearMap.adjoint (V₁ (π₁ a η))⟫_ℂ =
      ⟪ζ, π₂ a (V₂.toContinuousLinearMap.adjoint (V₁ η))⟫_ℂ
    calc ⟪ζ, V₂.toContinuousLinearMap.adjoint (V₁ (π₁ a η))⟫_ℂ
        = ⟪V₂.toContinuousLinearMap ζ, V₁ (π₁ a η)⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = ⟪V₂ ζ, π₃ a (V₁ η)⟫_ℂ := by
          rw [LinearIsometry.coe_toContinuousLinearMap, hV₁ a η]
      _ = ⟪(π₃ a).adjoint (V₂ ζ), V₁ η⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪π₃ (star a) (V₂ ζ), V₁ η⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      _ = ⟪V₂ (π₂ (star a) ζ), V₁ η⟫_ℂ := by rw [← hV₂ (star a) ζ]
      _ = ⟪V₂.toContinuousLinearMap (π₂ (star a) ζ), V₁ η⟫_ℂ := rfl
      _ = ⟪π₂ (star a) ζ, V₂.toContinuousLinearMap.adjoint (V₁ η)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪(π₂ a).adjoint ζ, V₂.toContinuousLinearMap.adjoint (V₁ η)⟫_ℂ := by
          rw [map_star, ContinuousLinearMap.star_eq_adjoint]
      _ = ⟪ζ, π₂ a (V₂.toContinuousLinearMap.adjoint (V₁ η))⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _
  have hT0 : T = 0 := StarAlgHom.repDisjoint_iff_forall_intertwiner_eq_zero.mp hdisj T hT
  have h0 : ⟪ξ₂, T ξ₁⟫_ℂ = 0 := by rw [hT0]; simp
  change ⟪ξ₂, V₂.toContinuousLinearMap.adjoint (V₁ ξ₁)⟫_ℂ = 0 at h0
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap] at h0
  rw [← inner_conj_symm, h0, map_zero]

private lemma eq_diagJoinCP_of_blocks_eq_of_cpSingular {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ)
    (hsing : CPSingular hφ hψ)
    {θ : WeakMatrixMap A (k + ℓ)} (hθ : θ ∈ cpCone A (k + ℓ))
    (hL : diagBlockLeft θ = φ) (hR : diagBlockRight θ = ψ) :
    θ = diagJoinCP φ ψ := by
  have hdisj : StarAlgHom.RepDisjoint (minDilationRep hφ) (minDilationRep hψ) :=
    (cpSingular_iff hφ hψ).mp hsing
  let π' := minDilationRep hθ
  let z := minDilationTuple hθ
  have hrep_z : repType π' z = θ := repType_minDilation hθ
  have hrep_L : repType π' (leftTuple z) = φ := by
    rw [repType_leftTuple, hrep_z, hL]
  have hrep_R : repType π' (rightTuple z) = ψ := by
    rw [repType_rightTuple, hrep_z, hR]
  obtain ⟨V₁, hV₁_int, hV₁_tup⟩ := exists_linearIsometry_repType_eq hφ π' (leftTuple z) hrep_L
  obtain ⟨V₂, hV₂_int, hV₂_tup⟩ := exists_linearIsometry_repType_eq hψ π' (rightTuple z) hrep_R
  apply weakMatrixMap_ext; intro a r s
  rw [← hrep_z]
  refine Fin.addCases ?_ ?_ r <;> refine Fin.addCases ?_ ?_ s
  · intro j i
    rw [diagJoinCP_apply_entry_castAdd, ← hL, diagBlockLeft_apply_entry, hrep_z]
  · intro j i
    rw [diagJoinCP_apply_entry_castAdd_natAdd, repType_apply_entry]
    have hxi : z (Fin.castAdd ℓ i) = V₁ (minDilationTuple hφ i) := (hV₁_tup i).symm
    have hyj : π' a (z (Fin.natAdd k j)) = V₂ (minDilationRep hψ a (minDilationTuple hψ j)) := by
      rw [← rightTuple_apply z j, ← hV₂_tup j, ← hV₂_int a]
    rw [hxi, hyj]
    exact inner_zero_of_repDisjoint_intertwiner hdisj V₁ hV₁_int V₂ hV₂_int _ _
  · intro j i
    rw [diagJoinCP_apply_entry_natAdd_castAdd, repType_apply_entry]
    have hyi : z (Fin.natAdd k i) = V₂ (minDilationTuple hψ i) := (hV₂_tup i).symm
    have hxj : π' a (z (Fin.castAdd ℓ j)) = V₁ (minDilationRep hφ a (minDilationTuple hφ j)) := by
      rw [← leftTuple_apply z j, ← hV₁_tup j, ← hV₁_int a]
    rw [hyi, hxj]
    exact inner_zero_of_repDisjoint_intertwiner hdisj.symm V₂ hV₂_int V₁ hV₁_int _ _
  · intro j i
    rw [diagJoinCP_apply_entry_natAdd, ← hR, diagBlockRight_apply_entry, hrep_z]

private lemma isCompact_cpCone_diagNorm_le {n : ℕ} (hn : 0 < n) (M : ℝ) (hM : 0 ≤ M) :
    IsCompact {θ ∈ cpCone A n |
      ∀ r : Fin n, ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ 1)) r r‖ ≤ M} := by
  let K : Set (WeakMatrixMap A n) :=
    {θ ∈ cpCone A n | ∀ r : Fin n, ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ 1)) r r‖ ≤ M}
  have hK_closed : IsClosed K := by
    have heq : K = cpCone A n ∩ ⋂ r : Fin n,
        (fun θ : WeakMatrixMap A n ↦
          ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ 1)) r r‖) ⁻¹' Set.Iic M := by
      ext θ; simp [K]
    rw [heq]
    exact (isClosed_cpCone hn).inter (isClosed_iInter fun r ↦
      isClosed_Iic.preimage (continuous_norm.comp
        ((weakMatrixMap_continuous_iff.mp continuous_id) 1 r r)))
  have hsub : WeakDual.toStrongDual '' (matrixPairingHomeo (A := A) hn '' K) ⊆
      Metric.closedBall (0 : StrongDual ℂ (CStarMatrix (Fin n) (Fin n) A)) ((n : ℝ) * M) := by
    rintro _ ⟨_, ⟨θ, ⟨hθ_cp, hθ_diag⟩, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro b
    let π := minDilationRep hθ_cp
    let v := minDilationTuple hθ_cp
    have hentry_rep : ∀ (a : A) (r s : Fin n),
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) r s = ⟪v r, π a (v s)⟫_ℂ := by
      intro a r s
      have he := congrArg (fun η : WeakMatrixMap A n ↦
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) r s) (repType_minDilation hθ_cp)
      rw [repType_apply_entry] at he
      exact he.symm
    have hv_norm : ∀ r : Fin n, ‖v r‖ ≤ Real.sqrt M := by
      intro r
      have hdiag : ((‖v r‖ ^ 2 : ℝ) : ℂ) =
          (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ 1)) r r := by
        rw [hentry_rep 1 r r, map_one, one_apply_eq_self, Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v r)).symm
      have hsq : ‖v r‖ ^ 2 ≤ M := by
        have hnorm_eq : ‖v r‖ ^ 2 = ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ 1)) r r‖ := by
          rw [← hdiag, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        rw [hnorm_eq]; exact hθ_diag r
      exact Real.le_sqrt_of_sq_le hsq
    have hpair : WeakDual.toStrongDual (matrixPairingHomeo hn θ) b =
        ((n : ℂ)⁻¹) * ∑ r : Fin n, ∑ s : Fin n,
          ⟪v r, π (CStarMatrix.ofMatrix.symm b r s) (v s)⟫_ℂ := by
      rw [WeakDual.toStrongDual_apply, matrixPairingHomeo_apply, matrixPairing_apply]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      exact hentry_rep _ r s
    rw [hpair, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ r : Fin n, ∑ s : Fin n,
        ⟪v r, π (CStarMatrix.ofMatrix.symm b r s) (v s)⟫_ℂ‖ ≤ (n : ℝ) * ((n : ℝ) * (M * ‖b‖)) := by
      calc ‖∑ r : Fin n, ∑ s : Fin n, ⟪v r, π (CStarMatrix.ofMatrix.symm b r s) (v s)⟫_ℂ‖
          ≤ ∑ r : Fin n, ∑ s : Fin n, ‖⟪v r, π (CStarMatrix.ofMatrix.symm b r s) (v s)⟫_ℂ‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ norm_sum_le _ _)
        _ ≤ ∑ r : Fin n, ∑ s : Fin n, M * ‖b‖ := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            have hb_entry : ‖CStarMatrix.ofMatrix.symm b r s‖ ≤ ‖b‖ :=
              CStarMatrix.norm_entry_le_norm (M := b) (i := r) (j := s)
            have hop : ‖π (CStarMatrix.ofMatrix.symm b r s) (v s)‖ ≤ ‖b‖ * Real.sqrt M := by
              calc ‖π (CStarMatrix.ofMatrix.symm b r s) (v s)‖
                  ≤ ‖π (CStarMatrix.ofMatrix.symm b r s)‖ * ‖v s‖ :=
                    (π _).le_opNorm _
                _ ≤ ‖CStarMatrix.ofMatrix.symm b r s‖ * ‖v s‖ :=
                    mul_le_mul_of_nonneg_right
                      (NonUnitalStarAlgHom.norm_apply_le π (CStarMatrix.ofMatrix.symm b r s))
                      (norm_nonneg _)
                _ ≤ ‖b‖ * Real.sqrt M :=
                    mul_le_mul hb_entry (hv_norm s) (norm_nonneg _) (norm_nonneg _)
            calc ‖⟪v r, π (CStarMatrix.ofMatrix.symm b r s) (v s)⟫_ℂ‖
                ≤ ‖v r‖ * ‖π (CStarMatrix.ofMatrix.symm b r s) (v s)‖ := norm_inner_le_norm _ _
              _ ≤ Real.sqrt M * (‖b‖ * Real.sqrt M) :=
                  mul_le_mul (hv_norm r) hop (norm_nonneg _) (Real.sqrt_nonneg _)
              _ = (Real.sqrt M * Real.sqrt M) * ‖b‖ := by ring
              _ = M * ‖b‖ := by rw [Real.mul_self_sqrt hM]
        _ = (n : ℝ) * ((n : ℝ) * (M * ‖b‖)) := by simp
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc (n : ℝ)⁻¹ * ‖∑ r : Fin n, ∑ s : Fin n,
          ⟪v r, π (CStarMatrix.ofMatrix.symm b r s) (v s)⟫_ℂ‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) * (M * ‖b‖))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (n : ℝ) * M * ‖b‖ := by field_simp [hn_ne]
  have hclosed_wd : IsClosed (matrixPairingHomeo (A := A) hn '' K) :=
    (matrixPairingHomeo hn).isClosed_image.mpr hK_closed
  have hcomp_wd : IsCompact (matrixPairingHomeo (A := A) hn '' K) :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ (CStarMatrix (Fin n) (Fin n) A))
      ((n : ℝ) * M)).of_isClosed_subset hclosed_wd fun ω hω ↦ hsub ⟨ω, hω, rfl⟩
  have hpre : K = (matrixPairingHomeo (A := A) hn).symm ''
      (matrixPairingHomeo (A := A) hn '' K) := by
    ext θ; simp
  change IsCompact K
  rw [hpre]
  exact hcomp_wd.image (matrixPairingHomeo hn).symm.continuous

/-- Weak* neighborhood isolation of `CStarAlgebra.diagJoinCP φ ψ` inside `cpCone A (k + ℓ)` when
`φ` and `ψ` are mutually singular. -/
theorem exists_nhds_diagJoinCP_of_cpSingular {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ)
    (hsing : CPSingular hφ hψ)
    {O : Set (WeakMatrixMap A (k + ℓ))} (hO : O ∈ nhds (diagJoinCP φ ψ)) :
    ∃ U ∈ nhds φ, ∃ V ∈ nhds ψ,
      ∀ θ ∈ cpCone A (k + ℓ), diagBlockLeft θ ∈ U → diagBlockRight θ ∈ V → θ ∈ O := by
  by_cases hn : k + ℓ = 0
  · refine ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, fun θ _ _ _ ↦ ?_⟩
    have heq : θ = diagJoinCP φ ψ := by
      apply weakMatrixMap_ext; intro a r s
      have hr : r.1 < k + ℓ := r.2
      omega
    rw [heq]; exact mem_of_mem_nhds hO
  · have hn_pos : 0 < k + ℓ := Nat.pos_of_ne_zero hn
    let M : ℝ :=
      (∑ i : Fin k, ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ 1)) i i‖) +
      (∑ j : Fin ℓ, ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ 1)) j j‖) + 1
    have hM : 0 ≤ M := by positivity
    let U₀ : Set (WeakMatrixMap A k) :=
      {φ' | ∀ i : Fin k, ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ' 1)) i i‖ <
        ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ 1)) i i‖ + 1}
    let V₀ : Set (WeakMatrixMap A ℓ) :=
      {ψ' | ∀ j : Fin ℓ, ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ' 1)) j j‖ <
        ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ 1)) j j‖ + 1}
    have hU₀ : U₀ ∈ nhds φ := by
      have heq : U₀ = ⋂ i : Fin k,
          (fun φ' : WeakMatrixMap A k ↦
            ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ' 1)) i i‖) ⁻¹'
            Set.Iio (‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ 1)) i i‖ + 1) := by
        ext φ'; simp [U₀]
      rw [heq]
      refine (isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_norm.comp
        ((weakMatrixMap_continuous_iff.mp continuous_id) 1 i i))).mem_nhds ?_
      exact Set.mem_iInter.mpr fun i ↦ by simp
    have hV₀ : V₀ ∈ nhds ψ := by
      have heq : V₀ = ⋂ j : Fin ℓ,
          (fun ψ' : WeakMatrixMap A ℓ ↦
            ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ' 1)) j j‖) ⁻¹'
            Set.Iio (‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ 1)) j j‖ + 1) := by
        ext ψ'; simp [V₀]
      rw [heq]
      refine (isOpen_iInter_of_finite fun j ↦ isOpen_Iio.preimage (continuous_norm.comp
        ((weakMatrixMap_continuous_iff.mp continuous_id) 1 j j))).mem_nhds ?_
      exact Set.mem_iInter.mpr fun j ↦ by simp
    let K : Set (WeakMatrixMap A (k + ℓ)) :=
      {θ ∈ cpCone A (k + ℓ) |
        ∀ r : Fin (k + ℓ), ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ 1)) r r‖ ≤ M}
    have hK_comp : IsCompact K := isCompact_cpCone_diagNorm_le hn_pos M hM
    let O₁ := interior O
    have hO₁_open : IsOpen O₁ := isOpen_interior
    have hO₁_mem : diagJoinCP φ ψ ∈ O₁ := mem_interior_iff_mem_nhds.mpr hO
    let proj : WeakMatrixMap A (k + ℓ) → WeakMatrixMap A k × WeakMatrixMap A ℓ :=
      fun θ ↦ (diagBlockLeft θ, diagBlockRight θ)
    have hproj_cont : Continuous proj :=
      (continuous_diagBlockLeft k ℓ).prodMk (continuous_diagBlockRight k ℓ)
    have hF_closed : IsClosed (proj '' (K \ O₁)) :=
      ((hK_comp.diff hO₁_open).image hproj_cont).isClosed
    have hnot_mem : (φ, ψ) ∉ proj '' (K \ O₁) := by
      rintro ⟨θ', ⟨hθ'K, hθ'O₁⟩, hproj_eq⟩
      have hL : diagBlockLeft θ' = φ := congrArg Prod.fst hproj_eq
      have hR : diagBlockRight θ' = ψ := congrArg Prod.snd hproj_eq
      have heq := eq_diagJoinCP_of_blocks_eq_of_cpSingular hφ hψ hsing hθ'K.1 hL hR
      exact hθ'O₁ (heq ▸ hO₁_mem)
    obtain ⟨U₁, hU₁, V₁, hV₁, hprod_sub⟩ :=
      mem_nhds_prod_iff.mp (hF_closed.isOpen_compl.mem_nhds hnot_mem)
    refine ⟨U₀ ∩ U₁, Filter.inter_mem hU₀ hU₁, V₀ ∩ V₁, Filter.inter_mem hV₀ hV₁, ?_⟩
    intro θ hθ_cp hθU hθV
    have hθK : θ ∈ K := by
      refine ⟨hθ_cp, fun r ↦ ?_⟩
      refine Fin.addCases ?_ ?_ r
      · intro i
        have hlt := hθU.1 i
        rw [diagBlockLeft_apply_entry] at hlt
        have hsum := Finset.single_le_sum
          (f := fun i' : Fin k ↦ ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ 1)) i' i'‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
        have hsum2 : 0 ≤ ∑ j : Fin ℓ,
            ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ 1)) j j‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        dsimp only [M]; linarith
      · intro j
        have hlt := hθV.1 j
        rw [diagBlockRight_apply_entry] at hlt
        have hsum := Finset.single_le_sum
          (f := fun j' : Fin ℓ ↦ ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ 1)) j' j'‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
        have hsum1 : 0 ≤ ∑ i : Fin k,
            ‖(CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ 1)) i i‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        dsimp only [M]; linarith
    by_contra hnotO
    have hnotO₁ : θ ∉ O₁ := fun h ↦ hnotO (interior_subset h)
    exact hprod_sub (Set.mk_mem_prod hθU.2 hθV.2) ⟨θ, ⟨hθK, hnotO₁⟩, rfl⟩

/-- Concatenating typical tuples of mutually singular CP maps produces typical tuples of their
block-diagonal joining `CStarAlgebra.diagJoinCP`. -/
theorem typicalTuples_diagJoinCP_of_cpSingular {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ cpCone A ℓ)
    (hsing : CPSingular hφ hψ)
    {O : Set (WeakMatrixMap A (k + ℓ))} (hO : O ∈ nhds (diagJoinCP φ ψ)) :
    ∃ U ∈ nhds φ, ∃ V ∈ nhds ψ,
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
        (x : PiLp 2 (fun _ : Fin k ↦ H)) (y : PiLp 2 (fun _ : Fin ℓ ↦ H)),
        x ∈ typicalTuples π U → y ∈ typicalTuples π V →
          appendTuple x y ∈ typicalTuples π O := by
  obtain ⟨U, hU, V, hV, hsub⟩ := exists_nhds_diagJoinCP_of_cpSingular hφ hψ hsing hO
  refine ⟨U, hU, V, hV, fun π x y hx hy ↦ ?_⟩
  simp only [mem_typicalTuples_iff] at hx hy ⊢
  refine hsub (repType π (appendTuple x y)) (repType_mem_cpCone π _) ?_ ?_
  · rw [← repType_leftTuple, leftTuple_appendTuple]; exact hx
  · rw [← repType_rightTuple, rightTuple_appendTuple]; exact hy

/-- Splitting tuples in a sufficiently small weak* neighborhood of `CStarAlgebra.diagJoinCP φ ψ`
yields typical tuples in arbitrary weak* neighborhoods of `φ` and `ψ`. -/
theorem typicalTuples_diagJoinCP_subset {k ℓ : ℕ}
    (φ : WeakMatrixMap A k) (ψ : WeakMatrixMap A ℓ)
    {U : Set (WeakMatrixMap A k)} (hU : U ∈ nhds φ)
    {V : Set (WeakMatrixMap A ℓ)} (hV : V ∈ nhds ψ) :
    ∃ O ∈ nhds (diagJoinCP φ ψ),
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : PiLp 2 (fun _ : Fin (k + ℓ) ↦ H)),
        z ∈ typicalTuples π O →
          leftTuple z ∈ typicalTuples π U ∧ rightTuple z ∈ typicalTuples π V := by
  let O : Set (WeakMatrixMap A (k + ℓ)) := (diagBlockLeft ⁻¹' U) ∩ (diagBlockRight ⁻¹' V)
  have hO : O ∈ nhds (diagJoinCP φ ψ) := by
    refine Filter.inter_mem ?_ ?_
    · exact (continuous_diagBlockLeft k ℓ).continuousAt
        (by simpa [diagBlockLeft_diagJoinCP] using hU)
    · exact (continuous_diagBlockRight k ℓ).continuousAt
        (by simpa [diagBlockRight_diagJoinCP] using hV)
  refine ⟨O, hO, fun π z hz ↦ ?_⟩
  simp only [mem_typicalTuples_iff] at hz ⊢
  exact ⟨by rw [repType_leftTuple]; exact hz.1, by rw [repType_rightTuple]; exact hz.2⟩

omit [PartialOrder A] [StarOrderedRing A] in
/-- Conjugation of `θ : WeakMatrixMap A m` by `Uᵀ.map (algebraMap ℂ A)` acts on matrix values as
`Uᴴ * θ(b) * U`. -/
@[simp] theorem matrixConjCP_transpose_algebraMap_apply {k m : ℕ} (U : Matrix (Fin m) (Fin k) ℂ)
    (θ : WeakMatrixMap A m) (b : A) :
    CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (matrixConjCP (Uᵀ.map (algebraMap ℂ A)) θ) b) =
      Uᴴ * CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ b) * U := by
  ext r s
  rw [matrixConjCP_apply_entry]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Matrix.transpose_apply]
  have hterm : ∀ i j : Fin m,
      (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap θ (star (algebraMap ℂ A (U i r)) * b * algebraMap ℂ A (U j s)))) i j =
      star (U i r) * (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ b)) i j * U j s := by
    intro i j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, map_smul]
    change ((U j s * star (U i r)) • (ofWeakMatrixMap θ) b) i j = _
    rw [CStarMatrix.smul_apply, smul_eq_mul]
    change (U j s * star (U i r)) *
      (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap θ) b)) i j = _
    ring
  simp_rw [hterm, Finset.sum_mul]
  exact Finset.sum_comm

/-- A matrix-valued completely positive joining of `φ : WeakMatrixMap A k` and
`ψ : WeakMatrixMap A ℓ`, consisting of `θ ∈ ucpSpace A m` (`m ≤ k + ℓ`) compressing to `φ` and `ψ`
along complex Stiefel frames `U : Matrix.ComplexStiefel k m` and `V : Matrix.ComplexStiefel ℓ m`. -/
structure MatrixCPJoining {k ℓ : ℕ} (φ : WeakMatrixMap A k) (ψ : WeakMatrixMap A ℓ) where
  /-- Ambient matrix dimension of the joining. -/
  m : ℕ
  /-- Dimension bound `m ≤ k + ℓ`. -/
  hm : m ≤ k + ℓ
  /-- Ambient unital completely positive map in `ucpSpace A m`. -/
  θ : WeakMatrixMap A m
  /-- Proof that `θ` is unital and completely positive. -/
  hθ : θ ∈ ucpSpace A m
  /-- Left complex Stiefel frame in `V_k(ℂ^m)`. -/
  U : Matrix.ComplexStiefel k m
  /-- Right complex Stiefel frame in `V_ℓ(ℂ^m)`. -/
  V : Matrix.ComplexStiefel ℓ m
  /-- Compression along `Uᴴ` recovers `φ`. -/
  left_eq : matrixConjCP (U.1ᵀ.map (algebraMap ℂ A)) θ = φ
  /-- Compression along `Vᴴ` recovers `ψ`. -/
  right_eq : matrixConjCP (V.1ᵀ.map (algebraMap ℂ A)) θ = ψ

/-- The canonical block-diagonal joining `CStarAlgebra.diagJoinCP φ ψ` as a
`CStarAlgebra.MatrixCPJoining` for any `φ ∈ ucpSpace A k` and `ψ ∈ ucpSpace A ℓ`. -/
@[expose] noncomputable def diagMatrixCPJoining {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ ucpSpace A ℓ) :
    MatrixCPJoining φ ψ where
  m := k + ℓ
  hm := le_rfl
  θ := diagJoinCP φ ψ
  hθ := diagJoinCP_mem_ucpSpace hφ hψ
  U := ⟨Matrix.of fun (r : Fin (k + ℓ)) (i : Fin k) ↦
      if r = Fin.castAdd ℓ i then (1 : ℂ) else 0, by
    rw [PaperLib.Matrix.mem_complexStiefelSet_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.castAdd ℓ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.castAdd ℓ i ≠ Fin.castAdd ℓ j :=
          fun h ↦ hij (Fin.castAdd_injective k ℓ h)
        simp [hij, hne]
    · intro r _ hr; simp [hr]
    · intro hi; exact absurd (Finset.mem_univ _) hi⟩
  V := ⟨Matrix.of fun (r : Fin (k + ℓ)) (j : Fin ℓ) ↦
      if r = Fin.natAdd k j then (1 : ℂ) else 0, by
    rw [PaperLib.Matrix.mem_complexStiefelSet_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.natAdd k i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.natAdd k i ≠ Fin.natAdd k j :=
          fun h ↦ hij (Fin.natAdd_injective ℓ k h)
        simp [hij, hne]
    · intro r _ hr; simp [hr]
    · intro hi; exact absurd (Finset.mem_univ _) hi⟩
  left_eq := by
    apply weakMatrixMap_ext; intro a i j
    rw [matrixConjCP_apply_entry]
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.castAdd ℓ i)]
    · rw [Finset.sum_eq_single (Fin.castAdd ℓ j)]
      · simp [diagJoinCP_apply_entry_castAdd]
      · intro s _ hs; simp [hs]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    · intro r _ hr
      exact Finset.sum_eq_zero fun s _ ↦ by simp [hr]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  right_eq := by
    apply weakMatrixMap_ext; intro a i j
    rw [matrixConjCP_apply_entry]
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.natAdd k i)]
    · rw [Finset.sum_eq_single (Fin.natAdd k j)]
      · simp [diagJoinCP_apply_entry_natAdd]
      · intro s _ hs; simp [hs]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    · intro r _ hr
      exact Finset.sum_eq_zero fun s _ ↦ by simp [hr]
    · intro hi; exact absurd (Finset.mem_univ _) hi

/-- Middle dimension of `CStarAlgebra.diagMatrixCPJoining`. -/
@[simp] theorem diagMatrixCPJoining_m {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ ucpSpace A ℓ) :
    (diagMatrixCPJoining hφ hψ).m = k + ℓ := rfl

/-- Ambient unital CP map of `CStarAlgebra.diagMatrixCPJoining`. -/
@[simp] theorem diagMatrixCPJoining_θ {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ ucpSpace A ℓ) :
    (diagMatrixCPJoining hφ hψ).θ = diagJoinCP φ ψ := rfl

/-- Left Stiefel coordinate-embedding frame of `CStarAlgebra.diagMatrixCPJoining`. -/
theorem diagMatrixCPJoining_U {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ ucpSpace A ℓ) :
    ((diagMatrixCPJoining hφ hψ).U.1 : Matrix (Fin (k + ℓ)) (Fin k) ℂ) =
      Matrix.of fun r i ↦ if r = Fin.castAdd ℓ i then 1 else 0 := rfl

/-- Right Stiefel coordinate-embedding frame of `CStarAlgebra.diagMatrixCPJoining`. -/
theorem diagMatrixCPJoining_V {k ℓ : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ ucpSpace A k)
    {ψ : WeakMatrixMap A ℓ} (hψ : ψ ∈ ucpSpace A ℓ) :
    ((diagMatrixCPJoining hφ hψ).V.1 : Matrix (Fin (k + ℓ)) (Fin ℓ) ℂ) =
      Matrix.of fun r j ↦ if r = Fin.natAdd k j then 1 else 0 := rfl

/-- Non-vacuity witness: for every `k, ℓ : ℕ`, there exist genuine unital CP maps on `ℂ`
admitting a `CStarAlgebra.MatrixCPJoining`. -/
theorem exists_nonempty_matrixCPJoining (k ℓ : ℕ) :
    ∃ (φ : WeakMatrixMap ℂ k) (ψ : WeakMatrixMap ℂ ℓ),
      φ ∈ ucpSpace ℂ k ∧ ψ ∈ ucpSpace ℂ ℓ ∧ Nonempty (MatrixCPJoining φ ψ) := by
  let ω : WeakDual ℂ ℂ := StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)
  have hω_pos : ω ∈ posFunctionalCone ℂ :=
    mem_posFunctionalCone_iff.mpr fun z hz ↦ hz
  have hω_one : ω 1 = 1 := rfl
  refine ⟨diagScalarCP k ω, diagScalarCP ℓ ω,
    diagScalarCP_mem_ucpSpace hω_pos hω_one,
    diagScalarCP_mem_ucpSpace hω_pos hω_one,
    ⟨diagMatrixCPJoining (diagScalarCP_mem_ucpSpace hω_pos hω_one)
      (diagScalarCP_mem_ucpSpace hω_pos hω_one)⟩⟩

/-- Non-real complex unitary witness: for the unitary `2 × 2` complex Stiefel frame
`U = diag(1, i)` and any `θ : WeakMatrixMap ℂ 2`, conjugation by `U.1ᵀ.map (algebraMap ℂ ℂ)`
computes `U.1ᴴ * θ(b) * U.1`, scaling entry `(0, 1)` by `i` and entry `(1, 0)` by `-i` (and
sending `constScalarCP 2 id` at `1` to `!![1, Complex.I; -Complex.I, 1]`). -/
theorem matrixConjCP_transpose_nonreal_unitary_witness :
    ∃ U : Matrix.ComplexStiefel 2 2,
      U.1 = !![(1 : ℂ), 0; 0, Complex.I] ∧
      U.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (∀ (θ : WeakMatrixMap ℂ 2) (b : ℂ),
        CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap (matrixConjCP (U.1ᵀ.map (algebraMap ℂ ℂ)) θ) b) =
          U.1ᴴ * CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ b) * U.1 ∧
        (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap (matrixConjCP (U.1ᵀ.map (algebraMap ℂ ℂ)) θ) b)) 0 1 =
          Complex.I * (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ b)) 0 1 ∧
        (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap (matrixConjCP (U.1ᵀ.map (algebraMap ℂ ℂ)) θ) b)) 1 0 =
          -Complex.I * (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ b)) 1 0) ∧
      (let ω : WeakDual ℂ ℂ := StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)
       CStarMatrix.ofMatrix.symm
         (ofWeakMatrixMap
           (matrixConjCP (U.1ᵀ.map (algebraMap ℂ ℂ)) (constScalarCP 2 ω)) 1) =
         !![(1 : ℂ), Complex.I; -Complex.I, 1]) := by
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, Complex.I]
  have hU_stiefel : U₀ᴴ * U₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_unitary : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨U₀, (PaperLib.Matrix.mem_complexStiefelSet_iff U₀).mpr hU_stiefel⟩, rfl, hU_unitary,
    fun θ b ↦ ?_, ?_⟩
  · refine ⟨matrixConjCP_transpose_algebraMap_apply U₀ θ b, ?_, ?_⟩
    · rw [matrixConjCP_transpose_algebraMap_apply]
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · rw [matrixConjCP_transpose_algebraMap_apply]
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp only
    rw [matrixConjCP_transpose_algebraMap_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_two, constScalarCP_apply_entry]

end DiagIsolation

/-! ### Section 3: Sums of Mutually Singular Completely Positive Maps -/

section SingularAdd

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma add_mem_cpCone_local {k : ℕ} {φ ψ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) (hψ : ψ ∈ cpCone A k) : φ + ψ ∈ cpCone A k := by
  have hmid : ((1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • ψ) ∈ cpCone A k :=
    convex_cpCone k hφ hψ (by norm_num) (by norm_num) (by norm_num)
  have hle : CPLe 0 ((1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • ψ) := by
    rw [cpLe_iff, sub_zero]; exact hmid
  have h2 := cpLe_smul (show (0 : ℝ) ≤ 2 by norm_num) hle
  rw [cpLe_iff, smul_zero, sub_zero, smul_add, smul_smul, smul_smul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, one_smul] at h2
  exact h2

/-- If `appendTuple x y` has representation type `diagJoinCP φ ψ`, then `x + y` has
representation type `φ + ψ`. -/
theorem repType_add_of_repType_diagJoinCP {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x y : PiLp 2 (fun _ : Fin k ↦ H)) {φ ψ : WeakMatrixMap A k}
    (h : repType π (appendTuple x y) = diagJoinCP φ ψ) :
    repType π (x + y) = φ + ψ := by
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, PiLp.add_apply, PiLp.add_apply, map_add, inner_add_left,
    inner_add_right, inner_add_right]
  have h11 : ⟪x i, π a (x j)⟫_ℂ =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j := by
    have he := congrArg (fun η : WeakMatrixMap A (k + k) ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) (Fin.castAdd k i) (Fin.castAdd k j)) h
    rw [repType_apply_entry, appendTuple_castAdd, appendTuple_castAdd,
      diagJoinCP_apply_entry_castAdd] at he
    exact he
  have h12 : ⟪x i, π a (y j)⟫_ℂ = 0 := by
    have he := congrArg (fun η : WeakMatrixMap A (k + k) ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) (Fin.castAdd k i) (Fin.natAdd k j)) h
    rw [repType_apply_entry, appendTuple_castAdd, appendTuple_natAdd,
      diagJoinCP_apply_entry_castAdd_natAdd] at he
    exact he
  have h21 : ⟪y i, π a (x j)⟫_ℂ = 0 := by
    have he := congrArg (fun η : WeakMatrixMap A (k + k) ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) (Fin.natAdd k i) (Fin.castAdd k j)) h
    rw [repType_apply_entry, appendTuple_natAdd, appendTuple_castAdd,
      diagJoinCP_apply_entry_natAdd_castAdd] at he
    exact he
  have h22 : ⟪y i, π a (y j)⟫_ℂ =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ a)) i j := by
    have he := congrArg (fun η : WeakMatrixMap A (k + k) ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) (Fin.natAdd k i) (Fin.natAdd k j)) h
    rw [repType_apply_entry, appendTuple_natAdd, appendTuple_natAdd,
      diagJoinCP_apply_entry_natAdd] at he
    exact he
  rw [h11, h12, h21, h22]
  change (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap φ) a)) i j + 0 +
      (0 + (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap ψ) a)) i j) =
    (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap φ) a + (ofWeakMatrixMap ψ) a)) i j
  have hadd : (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap φ) a + (ofWeakMatrixMap ψ) a)) i j =
      (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap φ) a)) i j +
        (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap ψ) a)) i j :=
    CStarMatrix.add_apply _ _ i j
  rw [hadd]; ring

private lemma exists_commutant_diagJoinCP_of_cpSingular {k : ℕ} (hk_pos : 0 < k)
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A k} (hψ : ψ ∈ cpCone A k)
    (hsing : CPSingular hφ hψ) :
    let hsum := add_mem_cpCone_local hφ hψ
    ∃ T₁ T₂ : minDilationSpace hsum →L[ℂ] minDilationSpace hsum,
      T₁ ∈ (minDilationRep hsum).toNonUnitalStarAlgHom.commutant ∧ 0 ≤ T₁ ∧
      T₂ ∈ (minDilationRep hsum).toNonUnitalStarAlgHom.commutant ∧ 0 ≤ T₂ ∧
      repType (minDilationRep hsum)
        (StarAlgHom.finDiagOp k T₁ (minDilationTuple hsum)) = φ ∧
      repType (minDilationRep hsum)
        (StarAlgHom.finDiagOp k T₂ (minDilationTuple hsum)) = ψ ∧
      repType (minDilationRep hsum)
        (appendTuple (StarAlgHom.finDiagOp k T₁ (minDilationTuple hsum))
          (StarAlgHom.finDiagOp k T₂ (minDilationTuple hsum))) =
        diagJoinCP φ ψ := by
  have hdisj : StarAlgHom.RepDisjoint (minDilationRep hφ) (minDilationRep hψ) :=
    (cpSingular_iff hφ hψ).mp hsing
  let hsum : φ + ψ ∈ cpCone A k := add_mem_cpCone_local hφ hψ
  have hle_L : CPLe φ ((1 : ℝ) • repType (minDilationRep hsum) (minDilationTuple hsum)) := by
    rw [repType_minDilation hsum, one_smul, cpLe_iff, add_sub_cancel_left]; exact hψ
  have hle_R : CPLe ψ ((1 : ℝ) • repType (minDilationRep hsum) (minDilationTuple hsum)) := by
    rw [repType_minDilation hsum, one_smul, cpLe_iff, add_sub_cancel_right]; exact hφ
  obtain ⟨T₁, hT₁_comm, hT₁_pos, _, hrep₁⟩ := (cpLe_smul_iff_exists_commutant_sq hk_pos
    (minDilationRep hsum) (minDilationTuple hsum) (isCyclicSet_minDilation hsum)
    one_pos φ hφ).mp hle_L
  obtain ⟨T₂, hT₂_comm, hT₂_pos, _, hrep₂⟩ := (cpLe_smul_iff_exists_commutant_sq hk_pos
    (minDilationRep hsum) (minDilationTuple hsum) (isCyclicSet_minDilation hsum)
    one_pos ψ hψ).mp hle_R
  let x := StarAlgHom.finDiagOp k T₁ (minDilationTuple hsum)
  let y := StarAlgHom.finDiagOp k T₂ (minDilationTuple hsum)
  obtain ⟨V₁, hV₁_int, hV₁_tup⟩ :=
    exists_linearIsometry_repType_eq hφ (minDilationRep hsum) x hrep₁
  obtain ⟨V₂, hV₂_int, hV₂_tup⟩ :=
    exists_linearIsometry_repType_eq hψ (minDilationRep hsum) y hrep₂
  refine ⟨T₁, T₂, hT₁_comm, hT₁_pos, hT₂_comm, hT₂_pos, hrep₁, hrep₂,
    weakMatrixMap_ext fun a r s ↦ ?_⟩
  refine Fin.addCases ?_ ?_ r <;> refine Fin.addCases ?_ ?_ s
  · intro j i
    rw [diagJoinCP_apply_entry_castAdd, repType_apply_entry,
      appendTuple_castAdd, appendTuple_castAdd]
    have he := congrArg (fun η : WeakMatrixMap A k ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) i j) hrep₁
    rw [repType_apply_entry] at he
    exact he
  · intro j i
    rw [diagJoinCP_apply_entry_castAdd_natAdd, repType_apply_entry,
      appendTuple_castAdd, appendTuple_natAdd]
    have hxi : x i = V₁ (minDilationTuple hφ i) := (hV₁_tup i).symm
    have hyj : minDilationRep hsum a (y j) =
        V₂ (minDilationRep hψ a (minDilationTuple hψ j)) := by
      rw [← hV₂_tup j, ← hV₂_int a]
    rw [hxi, hyj]
    exact inner_zero_of_repDisjoint_intertwiner hdisj V₁ hV₁_int V₂ hV₂_int _ _
  · intro j i
    rw [diagJoinCP_apply_entry_natAdd_castAdd, repType_apply_entry,
      appendTuple_natAdd, appendTuple_castAdd]
    have hyi : y i = V₂ (minDilationTuple hψ i) := (hV₂_tup i).symm
    have hxj : minDilationRep hsum a (x j) =
        V₁ (minDilationRep hφ a (minDilationTuple hφ j)) := by
      rw [← hV₁_tup j, ← hV₁_int a]
    rw [hyi, hxj]
    exact inner_zero_of_repDisjoint_intertwiner hdisj.symm V₂ hV₂_int V₁ hV₁_int _ _
  · intro j i
    rw [diagJoinCP_apply_entry_natAdd, repType_apply_entry,
      appendTuple_natAdd, appendTuple_natAdd]
    have he := congrArg (fun η : WeakMatrixMap A k ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap η a)) i j) hrep₂
    rw [repType_apply_entry] at he
    exact he

/-- When `φ, ψ ∈ cpCone A k` are mutually singular, `diagJoinCP φ ψ` is realized as a
representation type of the minimal dilation representation of `φ + ψ`. -/
theorem diagJoinCP_associated_minDilation_add_of_cpSingular {k : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A k} (hψ : ψ ∈ cpCone A k)
    (hsing : CPSingular hφ hψ) :
    ∃ (hsum : φ + ψ ∈ cpCone A k)
      (z : PiLp 2 (fun _ : Fin (k + k) ↦ minDilationSpace hsum)),
      repType (minDilationRep hsum) z = diagJoinCP φ ψ := by
  have hsum : φ + ψ ∈ cpCone A k := add_mem_cpCone_local hφ hψ
  refine ⟨hsum, ?_⟩
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, weakMatrixMap_ext fun a r s ↦ ?_⟩
    have hr : r.1 < 0 + 0 := r.2
    omega
  · obtain ⟨T₁, T₂, _, _, _, _, _, _, hdiag⟩ :=
      exists_commutant_diagJoinCP_of_cpSingular (Nat.pos_of_ne_zero hk) hφ hψ hsing
    exact ⟨appendTuple (StarAlgHom.finDiagOp k T₁ (minDilationTuple hsum))
      (StarAlgHom.finDiagOp k T₂ (minDilationTuple hsum)), hdiag⟩

private noncomputable def fourBlockSumCLM {k : ℕ} (θ : WeakMatrixMap A (k + k))
    (i j : Fin k) : A →L[ℂ] ℂ :=
  weakEntryCLM θ (Fin.castAdd k i) (Fin.castAdd k j) +
  weakEntryCLM θ (Fin.castAdd k i) (Fin.natAdd k j) +
  weakEntryCLM θ (Fin.natAdd k i) (Fin.castAdd k j) +
  weakEntryCLM θ (Fin.natAdd k i) (Fin.natAdd k j)

private noncomputable def fourBlockSumMap {k : ℕ} (θ : WeakMatrixMap A (k + k)) :
    WeakMatrixMap A k :=
  toWeakMatrixMap
    (∑ i : Fin k, ∑ j : Fin k,
      (fourBlockSumCLM θ i j).smulRight
        (CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))))

omit [PartialOrder A] [StarOrderedRing A] in
private lemma fourBlockSumMap_apply_entry {k : ℕ} (θ : WeakMatrixMap A (k + k))
    (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (fourBlockSumMap θ) a)) i j =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.castAdd k i) (Fin.castAdd k j) +
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.castAdd k i) (Fin.natAdd k j) +
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.natAdd k i) (Fin.castAdd k j) +
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.natAdd k i) (Fin.natAdd k j) := by
  dsimp only [fourBlockSumMap]
  rw [ofWeakMatrixMap_toWeakMatrixMap]
  have heval : (CStarMatrix.ofMatrix.symm
      ((∑ i' : Fin k, ∑ j' : Fin k,
        (fourBlockSumCLM θ i' j').smulRight
          (CStarMatrix.ofMatrix (Matrix.single i' j' (1 : ℂ)))) a)) i j =
      ((∑ i' : Fin k, ∑ j' : Fin k,
        (fourBlockSumCLM θ i' j').smulRight
          (CStarMatrix.ofMatrix (Matrix.single i' j' (1 : ℂ)))) a) i j := rfl
  rw [heval, sum_apply, cstarMatrix_sum_apply, Finset.sum_eq_single i]
  · rw [sum_apply, cstarMatrix_sum_apply, Finset.sum_eq_single j]
    · simp [fourBlockSumCLM, weakEntryCLM_apply, Matrix.single]
    · intro j' _ hj'
      simp only [ContinuousLinearMap.smulRight_apply, CStarMatrix.smul_apply,
        CStarMatrix.ofMatrix_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h
      · exact absurd h.2 hj'
      · rfl
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    rw [sum_apply, cstarMatrix_sum_apply]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, CStarMatrix.smul_apply,
      CStarMatrix.ofMatrix_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · exact absurd h.1 hi'
    · rfl
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [PartialOrder A] [StarOrderedRing A] in
private lemma continuous_fourBlockSumMap (k : ℕ) :
    Continuous (fourBlockSumMap (A := A) (k := k)) := by
  rw [weakMatrixMap_continuous_iff]; intro a i j
  have hfun : (fun θ : WeakMatrixMap A (k + k) ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (fourBlockSumMap θ) a)) i j) =
      fun θ ↦
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.castAdd k i) (Fin.castAdd k j) +
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.castAdd k i) (Fin.natAdd k j) +
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.natAdd k i) (Fin.castAdd k j) +
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap θ a)) (Fin.natAdd k i) (Fin.natAdd k j) := by
    ext θ; exact fourBlockSumMap_apply_entry θ a i j
  rw [hfun]
  have hc := weakMatrixMap_continuous_iff.mp (continuous_id (X := WeakMatrixMap A (k + k)))
  exact (((hc a _ _).add (hc a _ _)).add (hc a _ _)).add (hc a _ _)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma fourBlockSumMap_diagJoinCP {k : ℕ} (φ ψ : WeakMatrixMap A k) :
    fourBlockSumMap (diagJoinCP φ ψ) = φ + ψ := by
  apply weakMatrixMap_ext; intro a i j
  rw [fourBlockSumMap_apply_entry, diagJoinCP_apply_entry_castAdd,
    diagJoinCP_apply_entry_castAdd_natAdd, diagJoinCP_apply_entry_natAdd_castAdd,
    diagJoinCP_apply_entry_natAdd]
  have hadd : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (φ + ψ) a)) i j =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j +
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ a)) i j := by
    change (CStarMatrix.ofMatrix.symm ((ofWeakMatrixMap φ) a + (ofWeakMatrixMap ψ) a)) i j = _
    exact CStarMatrix.add_apply _ _ i j
  rw [hadd]; ring

private lemma fourBlockSumMap_repType_appendTuple {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (x y : PiLp 2 (fun _ : Fin k ↦ H)) :
    fourBlockSumMap (repType π (appendTuple x y)) = repType π (x + y) := by
  apply weakMatrixMap_ext; intro a i j
  rw [fourBlockSumMap_apply_entry, repType_apply_entry, repType_apply_entry,
    repType_apply_entry, repType_apply_entry, repType_apply_entry,
    appendTuple_castAdd, appendTuple_castAdd, appendTuple_natAdd, appendTuple_natAdd,
    PiLp.add_apply, PiLp.add_apply, map_add, inner_add_left, inner_add_right, inner_add_right]
  ring

omit [PartialOrder A] [StarOrderedRing A] in
private lemma denseRange_matrixApply_of_isCyclicSet_local {H : Type*} [NormedAddCommGroup H]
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

omit [PartialOrder A] [StarOrderedRing A] in
private lemma matrixApply_add_one_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : Matrix (Fin k) (Fin k) A)
    (z : PiLp 2 (fun _ : Fin k ↦ H)) :
    π.matrixApply a z + π.matrixApply (1 - a) z = z := by
  rw [← add_apply, ← StarAlgHom.matrixApply_add,
    add_sub_cancel, StarAlgHom.matrixApply_one]
  rfl

/-- For mutually singular `φ, ψ ∈ cpCone A k`, any weak* neighborhood `W` of `φ + ψ`
contains the sum of typical tuples in suitable weak* neighborhoods `U` of `φ` and `V` of `ψ`. -/
theorem typicalTuples_add_of_cpSingular {k : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A k} (hψ : ψ ∈ cpCone A k)
    (hsing : CPSingular hφ hψ)
    {W : Set (WeakMatrixMap A k)} (hW : W ∈ nhds (φ + ψ)) :
    ∃ U ∈ nhds φ, ∃ V ∈ nhds ψ,
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
        typicalTuples π U + typicalTuples π V ⊆ typicalTuples π W := by
  have hO : fourBlockSumMap ⁻¹' W ∈ nhds (diagJoinCP φ ψ) :=
    (continuous_fourBlockSumMap k).continuousAt
      (by simpa [fourBlockSumMap_diagJoinCP] using hW)
  obtain ⟨U, hU, V, hV, hsub⟩ :=
    typicalTuples_diagJoinCP_of_cpSingular.{u, v} hφ hψ hsing (O := fourBlockSumMap ⁻¹' W) hO
  refine ⟨U, hU, V, hV, fun π _ hxy ↦ ?_⟩
  rcases hxy with ⟨x, hx, y, hy, rfl⟩
  have hmem := hsub π x y hx hy
  rw [mem_typicalTuples_iff, Set.mem_preimage, fourBlockSumMap_repType_appendTuple] at hmem
  exact (mem_typicalTuples_iff π W).mpr hmem

/-- Conversely, for mutually singular `φ, ψ ∈ cpCone A k` and arbitrary weak* neighborhoods `U`
of `φ` and `V` of `ψ`, there is a weak* neighborhood `W` of `φ + ψ` such that every typical tuple
in `typicalTuples π W` decomposes as a sum in `typicalTuples π U + typicalTuples π V`. -/
theorem typicalTuples_add_subset_of_cpSingular {k : ℕ}
    {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    {ψ : WeakMatrixMap A k} (hψ : ψ ∈ cpCone A k)
    (hsing : CPSingular hφ hψ)
    {U : Set (WeakMatrixMap A k)} (hU : U ∈ nhds φ)
    {V : Set (WeakMatrixMap A k)} (hV : V ∈ nhds ψ) :
    ∃ W ∈ nhds (φ + ψ),
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
        typicalTuples π W ⊆ typicalTuples π U + typicalTuples π V := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨Set.univ, Filter.univ_mem, fun π z _ ↦ ?_⟩
    have hzU : z ∈ typicalTuples π U := by
      rw [mem_typicalTuples_iff]
      have hrep : repType π z = φ := weakMatrixMap_ext fun _ i _ ↦ Fin.elim0 i
      rw [hrep]
      exact mem_of_mem_nhds hU
    have h0V : (0 : PiLp 2 (fun _ : Fin 0 ↦ _)) ∈ typicalTuples π V := by
      rw [mem_typicalTuples_iff]
      have hrep : repType π (0 : PiLp 2 (fun _ : Fin 0 ↦ _)) = ψ :=
        weakMatrixMap_ext fun _ i _ ↦ Fin.elim0 i
      rw [hrep]
      exact mem_of_mem_nhds hV
    exact ⟨z, hzU, 0, h0V, add_zero z⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    let hsum : φ + ψ ∈ cpCone A k := add_mem_cpCone_local hφ hψ
    let πγ := minDilationRep hsum
    let y := minDilationTuple hsum
    obtain ⟨T₁, T₂, hT₁_comm, hT₁_pos, hT₂_comm, hT₂_pos, hrep₁, hrep₂, hdiag⟩ :=
      exists_commutant_diagJoinCP_of_cpSingular hk_pos hφ hψ hsing
    let x₀ := StarAlgHom.finDiagOp k T₁ y
    let y₀ := StarAlgHom.finDiagOp k T₂ y
    have hrep_sum : repType πγ (StarAlgHom.finDiagOp k (T₁ + T₂) y) =
        repType πγ (StarAlgHom.finDiagOp k 1 y) := by
      have hL : StarAlgHom.finDiagOp k (T₁ + T₂) y = x₀ + y₀ := by
        rw [StarAlgHom.finDiagOp_add, add_apply]
      have hR : StarAlgHom.finDiagOp k 1 y = y := by
        rw [StarAlgHom.finDiagOp_one]; rfl
      rw [hL, hR, repType_add_of_repType_diagJoinCP πγ x₀ y₀ hdiag, repType_minDilation hsum]
    have hT_sum : T₁ + T₂ = 1 :=
      cpRadonNikodym_unique hk_pos πγ y (isCyclicSet_minDilation hsum)
        (add_mem hT₁_comm hT₂_comm) (add_nonneg hT₁_pos hT₂_pos)
        (one_mem _) zero_le_one hrep_sum
    have hx₀y₀ : x₀ + y₀ = y := by
      calc x₀ + y₀ = StarAlgHom.finDiagOp k (T₁ + T₂) y := by
            rw [StarAlgHom.finDiagOp_add, add_apply]
        _ = StarAlgHom.finDiagOp k 1 y := by rw [hT_sum]
        _ = y := by rw [StarAlgHom.finDiagOp_one]; rfl
    have hy₀_eq : y - x₀ = y₀ := by rw [← hx₀y₀, add_sub_cancel_left]
    let S : Set (PiLp 2 (fun _ : Fin k ↦ minDilationSpace hsum)) :=
      (repType πγ) ⁻¹' interior U ∩ (fun w ↦ repType πγ (y - w)) ⁻¹' interior V
    have hS_open : IsOpen S :=
      (isOpen_interior.preimage (continuous_repType πγ k)).inter
        (isOpen_interior.preimage
          ((continuous_repType πγ k).comp (continuous_const.sub continuous_id)))
    have hx₀_mem : x₀ ∈ S :=
      ⟨by rw [Set.mem_preimage, hrep₁]; exact mem_interior_iff_mem_nhds.mpr hU,
       by rw [Set.mem_preimage, hy₀_eq, hrep₂]; exact mem_interior_iff_mem_nhds.mpr hV⟩
    have hd := denseRange_matrixApply_of_isCyclicSet_local (ℓ := k) πγ y
      (isCyclicSet_minDilation hsum)
    rcases hd.exists_mem_open hS_open ⟨x₀, hx₀_mem⟩ with ⟨a, haU, haV⟩
    have haU_conj : matrixConjCP a (φ + ψ) ∈ interior U := by
      rw [← repType_minDilation hsum, matrixConjCP_repType]; exact haU
    have hsub_y : πγ.matrixApply (1 - a) y = y - πγ.matrixApply a y :=
      eq_sub_of_add_eq' (matrixApply_add_one_sub πγ a y)
    have haV_conj : matrixConjCP (1 - a) (φ + ψ) ∈ interior V := by
      rw [← repType_minDilation hsum, matrixConjCP_repType, hsub_y]; exact haV
    refine ⟨(matrixConjCP a) ⁻¹' U ∩ (matrixConjCP (1 - a)) ⁻¹' V,
      Filter.inter_mem
        ((continuous_matrixConjCP a).continuousAt.preimage_mem_nhds
          (Filter.mem_of_superset (isOpen_interior.mem_nhds haU_conj) interior_subset))
        ((continuous_matrixConjCP (1 - a)).continuousAt.preimage_mem_nhds
          (Filter.mem_of_superset (isOpen_interior.mem_nhds haV_conj) interior_subset)),
      fun π z hz ↦ ?_⟩
    rw [mem_typicalTuples_iff] at hz
    refine ⟨π.matrixApply a z, ?_, π.matrixApply (1 - a) z, ?_,
      matrixApply_add_one_sub π a z⟩
    · rw [mem_typicalTuples_iff, ← matrixConjCP_repType]; exact hz.1
    · rw [mem_typicalTuples_iff, ← matrixConjCP_repType]; exact hz.2

end SingularAdd

end CStarAlgebra
