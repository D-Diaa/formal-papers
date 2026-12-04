module

public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle

import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Abelian Central-Support Decomposition for Type I Von Neumann Algebras

This module proves the first structural step of the Type $\mathrm{I}$ classification theorem
(Takesaki I, Theorem V.1.27) for concrete von Neumann algebras `M : VonNeumannAlgebra H` on a
complex Hilbert space `H`, working strictly under standard Lean axioms:

1. Strong-operator convergence (`HasSum`) of pairwise orthogonal projection families in `M` to
   their projection supremum `projSupFamily`.
2. Every nonzero central projection `z` in a Type $\mathrm{I}$ concrete von Neumann algebra `M`
   dominates a nonzero central projection `z'` that decomposes as the strong-operator orthogonal
   sum of a nonempty family `e : ι → M` of pairwise orthogonal, mutually Murray–von Neumann
   equivalent, nonzero abelian projections each having central support `z'`.

## Main declarations

* `VonNeumannAlgebra.projSupFamily_hasSum_of_pairwise_mul_eq_zero_typeOne`: strong-operator
  `HasSum` convergence of pairwise orthogonal projections in `M` to `projSupFamily`.
* `VonNeumannAlgebra.exists_central_projSupFamily_abelian_of_isTypeI`: central-support abelian
  projection decomposition below any nonzero central projection of a Type $\mathrm{I}$ concrete
  von Neumann algebra.
-/

public section

open scoped InnerProductSpace
open TauCeti

namespace VonNeumannAlgebra

universe u

/-! ### Orthogonal Partial-Isometry Sums and Projection Suprema -/

section OrthogonalProjectionSum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma starProjection_congr_eq {U V : Submodule ℂ H}
    [hU : U.HasOrthogonalProjection] [hV : V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h
  exact congrArg (@Submodule.starProjection ℂ H _ _ _ U) (Subsingleton.elim hU hV)

private lemma inner_eq_zero_of_mul_eq_zero {a b : H →L[ℂ] H} (ha : IsStarProjection a)
    (hab : a * b = 0) {x y : H} (hx : x ∈ cornerSubspace a) (hy : y ∈ cornerSubspace b) :
    ⟪x, y⟫_ℂ = 0 := by
  rw [← mem_cornerSubspace_iff.mp hx, ← mem_cornerSubspace_iff.mp hy,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ha.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hab, zero_apply, inner_zero_right]

private lemma norm_eq_of_mem_initial_local {v : H →L[ℂ] H} {x : H}
    (hx : (star v * v) x = x) : ‖v x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : ⟪v x, v x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hx]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

private lemma starProjection_eq_projSupFamily_of_hasSum {ι : Type*} {M : VonNeumannAlgebra H}
    {P : M} (hP : IsStarProjection P) {q : ι → M}
    (hsum : ∀ x : H, HasSum (fun i ↦ (q i).1 x) (P.1 x)) (hPq : ∀ i, P * q i = q i) :
    P = projSupFamily q := by
  apply Subtype.ext
  rw [projSupFamily_def]
  obtain ⟨_, hP_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp (isStarProjection_coe hP)
  rw [hP_eq]
  have hcl_P : IsClosed ((P : H →L[ℂ] H).range : Set H) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range (isStarProjection_coe hP).isIdempotentElem
  refine starProjection_congr_eq (le_antisymm ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    refine mem_closure_of_tendsto (hsum x) (Filter.Eventually.of_forall fun F ↦ ?_)
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦
      Submodule.topologicalClosure_minimal _ ?_ hcl_P) hcl_P
    rintro _ ⟨x, rfl⟩
    exact ⟨(q i).1 x, DFunLike.congr_fun (congrArg Subtype.val (hPq i)) x⟩

private lemma summable_orthogonal_partialIsometries {ι : Type*} {M : VonNeumannAlgebra H}
    (v : ι → M) (hpi : ∀ i, IsPartialIsometry (v i))
    (horth : ∀ i j, i ≠ j →
      (star (v i) * v i) * (star (v j) * v j) = 0 ∧
        (v i * star (v i)) * (v j * star (v j)) = 0) (x : H) :
    Summable (fun i ↦ (v i).1 x) ∧ ‖∑' i, (v i).1 x‖ ≤ ‖x‖ := by
  let U_src (i : ι) := cornerSubspace (star (v i).1 * (v i).1)
  let U_rng (i : ι) := cornerSubspace ((v i).1 * star (v i).1)
  have hU_src : OrthogonalFamily ℂ (fun i ↦ U_src i) (fun i ↦ (U_src i).subtypeₗᵢ) :=
    fun i j hij a b ↦ inner_eq_zero_of_mul_eq_zero
      (isStarProjection_coe (hpi i).isStarProjection_star_mul_self)
      (congrArg Subtype.val (horth i j hij).1) a.2 b.2
  have hU_rng : OrthogonalFamily ℂ (fun i ↦ U_rng i) (fun i ↦ (U_rng i).subtypeₗᵢ) :=
    fun i j hij a b ↦ inner_eq_zero_of_mul_eq_zero
      (isStarProjection_coe (hpi i).isStarProjection_mul_star_self)
      (congrArg Subtype.val (horth i j hij).2) a.2 b.2
  have hv_rng (i : ι) : (v i).1 x ∈ U_rng i := mem_cornerSubspace_iff.mpr <|
    DFunLike.congr_fun (congrArg Subtype.val (hpi i).mul_star_mul_self) x
  have hv_src (i : ι) : (star (v i).1 * (v i).1) x ∈ U_src i := mem_cornerSubspace_iff.mpr <|
    DFunLike.congr_fun (congrArg Subtype.val
      (hpi i).isStarProjection_star_mul_self.isIdempotentElem.eq) x
  have hv_norm (i : ι) : ‖(v i).1 x‖ = ‖(star (v i).1 * (v i).1) x‖ := by
    rw [← show (v i).1 ((star (v i).1 * (v i).1) x) = (v i).1 x from
      DFunLike.congr_fun (congrArg Subtype.val (hpi i).mul_star_mul_self) x]
    exact norm_eq_of_mem_initial_local (mem_cornerSubspace_iff.mp (hv_src i))
  have hs_le (F : Finset ι) : ∑ i ∈ F, ‖(v i).1 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let q (i : ι) : U_src i := ⟨(star (v i).1 * (v i).1) x, hv_src i⟩
    set A : ℝ := ∑ i ∈ F, ‖(v i).1 x‖ ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsn : ‖∑ i ∈ F, (q i : H)‖ ^ 2 = A := (hU_src.norm_sum q F).trans <| Finset.sum_congr rfl
      fun i _ ↦ by change ‖(star (v i).1 * (v i).1) x‖ ^ 2 = ‖(v i).1 x‖ ^ 2; rw [hv_norm i]
    have hin : ⟪x, ∑ i ∈ F, (q i : H)⟫_ℂ = (A : ℂ) := by
      rw [inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪x, (star (v i).1 * (v i).1) x⟫_ℂ = _
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp
    have hcs : A ≤ ‖x‖ * ‖∑ i ∈ F, (q i : H)‖ := by
      rw [← show ‖(A : ℂ)‖ = A by rw [Complex.norm_real, Real.norm_of_nonneg hA_nn], ← hin]
      exact norm_inner_le_norm _ _
    nlinarith [(pow_le_pow_left₀ hA_nn hcs 2).trans_eq (by rw [mul_pow, hsn])]
  have hsum : Summable fun i ↦ (v i).1 x :=
    (hU_rng.summable_iff_norm_sq_summable (fun i ↦ ⟨(v i).1 x, hv_rng i⟩)).mpr
      (summable_of_sum_le (fun _ ↦ sq_nonneg _) hs_le)
  refine ⟨hsum, le_of_tendsto hsum.hasSum.norm (Filter.Eventually.of_forall fun F ↦ ?_)⟩
  have hF : ‖∑ i ∈ F, (v i).1 x‖ ^ 2 = ∑ i ∈ F, ‖(v i).1 x‖ ^ 2 :=
    hU_rng.norm_sum (fun i ↦ ⟨(v i).1 x, hv_rng i⟩) F
  nlinarith [hs_le F, norm_nonneg (∑ i ∈ F, (v i).1 x), norm_nonneg x]

private theorem exists_sotSumPartialIsometry {ι : Type*} {M : VonNeumannAlgebra H} (v : ι → M)
    (hpi : ∀ i, IsPartialIsometry (v i))
    (horth : ∀ i j, i ≠ j →
      (star (v i) * v i) * (star (v j) * v j) = 0 ∧
        (v i * star (v i)) * (v j * star (v j)) = 0) :
    ∃ W : M, IsPartialIsometry W ∧
      (∀ x : H, HasSum (fun i ↦ (v i).1 x) (W.1 x)) ∧
      (∀ x : H, HasSum (fun i ↦ (star (v i).1 * (v i).1) x) ((star W * W).1 x)) ∧
      (∀ x : H, HasSum (fun i ↦ ((v i).1 * star (v i).1) x) ((W * star W).1 x)) ∧
      (∀ i, W * (star (v i) * v i) = v i) ∧
      (∀ i, (v i * star (v i)) * W = v i) := by
  classical
  have hsum_v (x : H) : Summable fun i ↦ (v i).1 x :=
    (summable_orthogonal_partialIsometries v hpi horth x).1
  have hmap {A : H →L[ℂ] H} {g : ι → H} {y : H} (hg : HasSum g y) :
      HasSum (fun i ↦ A (g i)) (A y) := hg.map A.toLinearMap.toAddMonoidHom A.continuous
  let W : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' i, (v i).1 x
      map_add' := fun x y ↦ by simp_rw [map_add]; exact (hsum_v x).tsum_add (hsum_v y)
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, RingHom.id_apply]; exact ((hsum_v x).hasSum.const_smul c).tsum_eq }
    1 fun x ↦ by rw [one_mul]; exact (summable_orthogonal_partialIsometries v hpi horth x).2
  let Wm : M := ⟨W, M.commutant_commutant ▸ mem_commutant_iff.mpr fun B hB ↦
    ContinuousLinearMap.ext fun x ↦ by
      change B (∑' i, (v i).1 x) = ∑' i, (v i).1 (B x)
      rw [← (hmap (A := B) (hsum_v x).hasSum).tsum_eq]
      exact tsum_congr fun i ↦
        (DFunLike.congr_fun (mem_commutant_iff.mp hB (v i).1 (v i).2) x).symm⟩
  have hW_src_v (i : ι) (x : H) : W ((star (v i).1 * (v i).1) x) = (v i).1 x := by
    change ∑' j, (v j).1 ((star (v i).1 * (v i).1) x) = (v i).1 x
    rw [tsum_eq_single i fun j hj ↦ by
      change (v j * (star (v i) * v i)).1 x = 0
      rw [show v j * (star (v i) * v i) = 0 by
        rw [← (hpi j).mul_star_mul_self, mul_assoc (v j), mul_assoc (v j),
          (horth j i hj).1, mul_zero]]; simp]
    exact DFunLike.congr_fun (congrArg Subtype.val (hpi i).mul_star_mul_self) x
  have hstarW_v (i : ι) (x : H) : star W ((v i).1 x) = (star (v i).1 * (v i).1) x := by
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    let g : H →+ ℂ :=
      ⟨⟨fun z ↦ ⟪z, (v i).1 x⟫_ℂ, inner_zero_left _⟩, fun _ _ ↦ inner_add_left _ _ _⟩
    have hs1 : HasSum (fun j ↦ ⟪(v j).1 y, (v i).1 x⟫_ℂ) ⟪W y, (v i).1 x⟫_ℂ :=
      (hsum_v y).hasSum.map g (continuous_id.inner continuous_const)
    have hs2 : HasSum (fun j ↦ ⟪(v j).1 y, (v i).1 x⟫_ℂ) ⟪(v i).1 y, (v i).1 x⟫_ℂ :=
      hasSum_single i fun j hj ↦ inner_eq_zero_of_mul_eq_zero
        (isStarProjection_coe (hpi j).isStarProjection_mul_star_self)
        (congrArg Subtype.val (horth j i hj).2)
        (mem_cornerSubspace_iff.mpr <|
          DFunLike.congr_fun (congrArg Subtype.val (hpi j).mul_star_mul_self) y)
        (mem_cornerSubspace_iff.mpr <|
          DFunLike.congr_fun (congrArg Subtype.val (hpi i).mul_star_mul_self) x)
    rw [hs1.unique hs2, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hsum_src (x : H) : HasSum (fun i ↦ (star (v i).1 * (v i).1) x) ((star W * W) x) := by
    have h := hmap (A := star W) (hsum_v x).hasSum
    simp_rw [hstarW_v] at h; exact h
  have hW_pi : IsPartialIsometry Wm := by
    rw [TauCeti.isPartialIsometry_iff]; apply Subtype.ext; ext x
    have hs := hmap (A := W) (hsum_src x)
    simp_rw [hW_src_v] at hs; exact hs.unique (hsum_v x).hasSum
  have hW_mul_src (i : ι) : Wm * (star (v i) * v i) = v i :=
    Subtype.ext <| ContinuousLinearMap.ext fun x ↦ hW_src_v i x
  have hrng_mul_W (i : ι) : (v i * star (v i)) * Wm = v i := Subtype.ext <|
    ContinuousLinearMap.ext fun x ↦ by
      have hs := hmap (A := (v i).1 * star (v i).1) (hsum_v x).hasSum
      have hterm (j : ι) :
          ((v i).1 * star (v i).1) ((v j).1 x) = if j = i then (v i).1 x else 0 := by
        split_ifs with h
        · subst h; exact DFunLike.congr_fun (congrArg Subtype.val (hpi j).mul_star_mul_self) x
        · change ((v i * star (v i)) * v j).1 x = 0
          rw [show (v i * star (v i)) * v j = 0 by
            rw [← (hpi j).mul_star_mul_self, ← mul_assoc (v i * star (v i)) (v j * star (v j)),
              (horth i j (Ne.symm h)).2, zero_mul]]; simp
      exact hs.unique (by simpa [hterm] using hasSum_ite_eq i ((v i).1 x))
  have hstar_mul_rng (i : ι) : (star (v i) * v i) * star (v i) = star (v i) := by
    simpa [star_mul, mul_assoc] using congrArg star (hpi i).mul_star_mul_self
  have hstarW_apply (x : H) : HasSum (fun i ↦ (star (v i).1) x) ((star W) x) := by
    have hsum_star := (summable_orthogonal_partialIsometries (fun i ↦ star (v i))
      (fun i ↦ by rw [TauCeti.isPartialIsometry_iff, star_star]; exact hstar_mul_rng i)
      (fun i j hij ↦ by simpa [star_star] using And.symm (horth i j hij)) x).1
    have heq : ∑' i, (star (v i).1) x = (star W) x := ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      let g1 : H →+ ℂ := ⟨⟨fun z ↦ ⟪y, z⟫_ℂ, inner_zero_right _⟩, fun _ _ ↦ inner_add_right _ _ _⟩
      let g2 : H →+ ℂ := ⟨⟨fun z ↦ ⟪z, x⟫_ℂ, inner_zero_left _⟩, fun _ _ ↦ inner_add_left _ _ _⟩
      have hs1 := hsum_star.hasSum.map g1 (continuous_const.inner continuous_id)
      have hs2' : HasSum (fun i ↦ ⟪(v i).1 y, x⟫_ℂ) ⟪W y, x⟫_ℂ :=
        (hsum_v y).hasSum.map g2 (continuous_id.inner continuous_const)
      have hs2 : HasSum (fun i ↦ ⟪y, (star (v i).1) x⟫_ℂ) ⟪W y, x⟫_ℂ := by
        convert hs2' using 1
        ext i
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact hs1.unique hs2
    exact heq ▸ hsum_star.hasSum
  have hsum_rng (x : H) : HasSum (fun i ↦ ((v i).1 * star (v i).1) x) ((W * star W) x) := by
    have h := hmap (A := W) (hstarW_apply x)
    have hterm (i : ι) : W ((star (v i).1) x) = ((v i).1 * star (v i).1) x := by
      have h1 := DFunLike.congr_fun (congrArg Subtype.val (hstar_mul_rng i)) x
      change (star (v i).1 * (v i).1) ((star (v i).1) x) = (star (v i).1) x at h1
      rw [← h1, hW_src_v i, mul_apply_eq_comp]
    simpa [hterm] using h
  exact ⟨Wm, hW_pi, fun x ↦ (hsum_v x).hasSum, hsum_src, hsum_rng, hW_mul_src, hrng_mul_W⟩

/-- For pairwise orthogonal projections `p : ι → M` in a concrete von Neumann algebra `M`,
`(projSupFamily p).1 x` is the Hilbert-space strong-operator sum `∑' i, (p i).1 x`. -/
theorem projSupFamily_hasSum_of_pairwise_mul_eq_zero_typeOne {ι : Type*}
    {M : VonNeumannAlgebra H} (p : ι → M) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) (x : H) :
    HasSum (fun i ↦ (p i).1 x) ((projSupFamily p).1 x) := by
  have hpi : ∀ i, IsPartialIsometry (p i) := fun i ↦ by
    rw [TauCeti.isPartialIsometry_iff, (hp i).isSelfAdjoint.star_eq,
      (hp i).isIdempotentElem.eq, (hp i).isIdempotentElem.eq]
  have horth' : ∀ i j, i ≠ j →
      (star (p i) * p i) * (star (p j) * p j) = 0 ∧
        (p i * star (p i)) * (p j * star (p j)) = 0 := fun i j hij ↦ by
    simp only [(hp i).isSelfAdjoint.star_eq, (hp j).isSelfAdjoint.star_eq,
      (hp i).isIdempotentElem.eq, (hp j).isIdempotentElem.eq]
    exact ⟨horth i j hij, horth i j hij⟩
  obtain ⟨W, _, hsum_p, _, _, hW_mul_src, _⟩ := exists_sotSumPartialIsometry p hpi horth'
  have hself : star W = W := Subtype.ext <| ContinuousLinearMap.ext fun z ↦
    ext_inner_left ℂ fun u ↦ by
      rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      let g1 : H →+ ℂ :=
        ⟨⟨fun w ↦ ⟪w, z⟫_ℂ, inner_zero_left _⟩, fun _ _ ↦ inner_add_left _ _ _⟩
      let g2 : H →+ ℂ :=
        ⟨⟨fun w ↦ ⟪u, w⟫_ℂ, inner_zero_right _⟩, fun _ _ ↦ inner_add_right _ _ _⟩
      have hs1' : HasSum (fun i ↦ ⟪(p i).1 u, z⟫_ℂ) ⟪W.1 u, z⟫_ℂ :=
        (hsum_p u).map g1 (continuous_id.inner continuous_const)
      have hs1 : HasSum (fun i ↦ ⟪u, (p i).1 z⟫_ℂ) ⟪W.1 u, z⟫_ℂ := by
        convert hs1' using 1
        ext i
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          (isStarProjection_coe (hp i)).isSelfAdjoint.star_eq]
      have hs2 : HasSum (fun i ↦ ⟪u, (p i).1 z⟫_ℂ) ⟪u, W.1 z⟫_ℂ :=
        (hsum_p z).map g2 (continuous_const.inner continuous_id)
      exact hs1.unique hs2
  have hWp (i : ι) : W * p i = p i := by
    have h := hW_mul_src i
    rwa [(hp i).isSelfAdjoint.star_eq, (hp i).isIdempotentElem.eq] at h
  have hidem : W * W = W := Subtype.ext <| ContinuousLinearMap.ext fun z ↦ by
    have h1 : HasSum (fun i ↦ W.1 ((p i).1 z)) (W.1 (W.1 z)) :=
      (hsum_p z).map W.1.toLinearMap.toAddMonoidHom W.1.continuous
    have hterm (i : ι) : W.1 ((p i).1 z) = (p i).1 z :=
      DFunLike.congr_fun (congrArg Subtype.val (hWp i)) z
    simp_rw [hterm] at h1
    exact h1.unique (hsum_p z)
  exact (starProjection_eq_projSupFamily_of_hasSum ⟨hidem, hself⟩ hsum_p hWp) ▸ hsum_p x

end OrthogonalProjectionSum

/-! ### Central Support, Generalized Comparison, and Abelian Subprojections -/

section CentralSupportAndComparison

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isPartialIsometry_of_isStarProjection_star_mul_self {N : VonNeumannAlgebra H}
    {u : N} (h : IsStarProjection (star u * u)) : IsPartialIsometry u := by
  have h1 : IsPartialIsometry u.1 := ContinuousLinearMap.isPartialIsometry_iff_starMul.mp
    (ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mpr <| by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
      exact isStarProjection_coe h)
  rw [TauCeti.isPartialIsometry_iff]
  exact Subtype.ext h1.mul_star_mul_self

private lemma isCentralStarProjection_one_sub {N : VonNeumannAlgebra H} {z : N}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, fun a ↦ by rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm a]⟩

private lemma isCentralStarProjection_mul {N : VonNeumannAlgebra H} {z₁ z₂ : N}
    (hz₁ : StarProjection.IsCentralStarProjection z₁)
    (hz₂ : StarProjection.IsCentralStarProjection z₂) :
    StarProjection.IsCentralStarProjection (z₁ * z₂) :=
  ⟨hz₁.isStarProjection_mul hz₂.isStarProjection, fun a ↦ by
    rw [← mul_assoc, hz₁.mul_comm a, mul_assoc, hz₂.mul_comm a, ← mul_assoc]⟩

private lemma projLe_mul_central {N : VonNeumannAlgebra H} {z p : N}
    (_hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    StarProjection.ProjLe (z * p) p := by
  rw [StarProjection.projLe_iff, mul_assoc, hp.isIdempotentElem.eq]

private lemma projLe_mul_central_left {N : VonNeumannAlgebra H} {z p : N}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.ProjLe (z * p) z := by
  rw [StarProjection.projLe_iff, mul_assoc, hz.mul_comm p, ← mul_assoc,
    hz.isStarProjection.isIdempotentElem.eq]

private def centralSupportSubspace (N : VonNeumannAlgebra H) (e : N) : Submodule ℂ H :=
  (Submodule.span ℂ {v : H | ∃ a : N, ∃ x : H, v = a.1 (e.1 x)}).topologicalClosure

private lemma hasOrthogonalProjection_centralSupportSubspace (N : VonNeumannAlgebra H) (e : N) :
    (centralSupportSubspace N e).HasOrthogonalProjection :=
  have : CompleteSpace (centralSupportSubspace N e) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace (centralSupportSubspace N e)

private lemma centralSupportSubspace_starProjection_mem (N : VonNeumannAlgebra H) (e : N) :
    let _ := hasOrthogonalProjection_centralSupportSubspace N e
    (centralSupportSubspace N e).starProjection ∈ N ∧
      (centralSupportSubspace N e).starProjection ∈ N.commutant := by
  let _ := hasOrthogonalProjection_centralSupportSubspace N e
  let S₀ : Set H := {v | ∃ a : N, ∃ x : H, v = a.1 (e.1 x)}
  let K : Submodule ℂ H := centralSupportSubspace N e
  have hcl {T : H →L[ℂ] H} (hS : ∀ y ∈ S₀, T y ∈ Submodule.span ℂ S₀) :
      K ∈ Module.End.invtSubmodule (T : Module.End ℂ H) := (Module.End.mem_invtSubmodule _).mpr <|
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun y hy ↦ (Submodule.span ℂ S₀).le_topologicalClosure (hS y hy))
      ((Submodule.span ℂ S₀).isClosed_topologicalClosure.preimage T.continuous)
  have hinvN {T : H →L[ℂ] H} (hTN : T ∈ N) := hcl (T := T) fun _ ⟨a, v, hv⟩ ↦
    hv ▸ Submodule.subset_span ⟨⟨T, hTN⟩ * a, v, rfl⟩
  have hinvC {B : H →L[ℂ] H} (hB : B ∈ N.commutant) := hcl (T := B) fun _ ⟨a, v, hv⟩ ↦
    hv ▸ Submodule.subset_span ⟨a, B v,
      (show B (a.1 (e.1 v)) = a.1 (B (e.1 v)) from
        (DFunLike.congr_fun (mem_commutant_iff.mp hB a.1 a.2) (e.1 v)).symm).trans
        (congrArg a.1 (DFunLike.congr_fun (mem_commutant_iff.mp hB e.1 e.2) v).symm)⟩
  let Z : H →L[ℂ] H := K.starProjection
  have hred {T : H →L[ℂ] H} (h1 : K ∈ Module.End.invtSubmodule (T : Module.End ℂ H))
      (h2 : K ∈ Module.End.invtSubmodule ((star T : H →L[ℂ] H) : Module.End ℂ H)) :
      T * Z = Z * T := (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨h1, by simpa [← ContinuousLinearMap.star_eq_adjoint] using h2⟩)).eq.symm
  have hZn : Z ∈ N := by
    rw [← N.commutant_commutant, mem_commutant_iff]
    exact fun _ hB ↦ hred (hinvC hB) (hinvC (star_mem hB))
  exact ⟨hZn, mem_commutant_iff.mpr fun _ hT ↦ hred (hinvN hT) (hinvN (star_mem hT))⟩

private noncomputable def centralSupport (N : VonNeumannAlgebra H) (e : N) : N :=
  let _ := hasOrthogonalProjection_centralSupportSubspace N e
  ⟨(centralSupportSubspace N e).starProjection,
    (centralSupportSubspace_starProjection_mem N e).1⟩

private lemma isCentralStarProjection_centralSupport (N : VonNeumannAlgebra H) (e : N) :
    StarProjection.IsCentralStarProjection (centralSupport N e) := by
  let _ := hasOrthogonalProjection_centralSupportSubspace N e
  exact ⟨⟨Subtype.ext
      (isStarProjection_starProjection (U := centralSupportSubspace N e)).isIdempotentElem.eq,
    Subtype.ext
      (isStarProjection_starProjection (U := centralSupportSubspace N e)).isSelfAdjoint.star_eq⟩,
    fun a ↦ Subtype.ext (mem_commutant_iff.mp
      (centralSupportSubspace_starProjection_mem N e).2 a.1 a.2)⟩

private lemma mul_centralSupport_eq_self (N : VonNeumannAlgebra H) (e : N) :
    centralSupport N e * e = e := by
  let _ := hasOrthogonalProjection_centralSupportSubspace N e
  apply Subtype.ext; ext x
  change (centralSupportSubspace N e).starProjection (e.1 x) = e.1 x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, x, by simp⟩))

private lemma projLe_centralSupport (N : VonNeumannAlgebra H) {e : N} (_he : IsStarProjection e) :
    StarProjection.ProjLe e (centralSupport N e) := by
  rw [StarProjection.projLe_iff, (isCentralStarProjection_centralSupport N e).mul_comm e]
  exact mul_centralSupport_eq_self N e

private lemma mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero (N : VonNeumannAlgebra H)
    {e f : N} (hf : IsStarProjection f) (hzero : ∀ a : N, f * a * e = 0) :
    f * centralSupport N e = 0 := by
  let _ := hasOrthogonalProjection_centralSupportSubspace N e
  rw [(isCentralStarProjection_centralSupport N e).mul_comm f]
  apply Subtype.ext; ext y
  change (centralSupportSubspace N e).starProjection (f.1 y) = 0
  have hfy : f.1 y ∈ (centralSupportSubspace N e)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun u hu ↦
    closure_minimal (fun v hv ↦ Submodule.span_induction (p := fun w _ ↦ ⟪w, f.1 y⟫_ℂ = 0)
      (by rintro _ ⟨a, x, rfl⟩
          rw [← (isStarProjection_coe hf).isSelfAdjoint.star_eq,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          change ⟪(f * a * e).1 x, y⟫_ℂ = 0
          rw [congrArg Subtype.val (hzero a)]; simp)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun c _ _ hw ↦ by rw [inner_smul_left, hw, mul_zero]) hv)
      (isClosed_singleton.preimage (continuous_id.inner continuous_const)) hu
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (centralSupportSubspace N e).zero_mem
    fun w hw ↦ by rw [sub_zero]; exact (Submodule.mem_orthogonal' _ _).mp hfy w hw

private lemma centralSupport_eq_zero_iff (N : VonNeumannAlgebra H) (e : N) :
    centralSupport N e = 0 ↔ e = 0 := by
  let _ := hasOrthogonalProjection_centralSupportSubspace N (0 : N)
  refine ⟨fun h0 ↦ by rw [← mul_centralSupport_eq_self N e, h0, zero_mul], fun he0 ↦ ?_⟩
  subst he0
  have hsub : centralSupportSubspace N (0 : N) = ⊥ := le_antisymm
    (Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨a, x, rfl⟩; simp)) isClosed_singleton) bot_le
  exact Subtype.ext <| ContinuousLinearMap.ext fun x ↦
    (Submodule.mem_bot ℂ).mp (hsub.le (Submodule.starProjection_apply_mem _ x))

private lemma projLe_central_of_mul_eq_self (N : VonNeumannAlgebra H) {e z : N}
    (hz : StarProjection.IsCentralStarProjection z) (hze : z * e = e) :
    StarProjection.ProjLe (centralSupport N e) z := by
  let _ := hasOrthogonalProjection_centralSupportSubspace N e
  rw [StarProjection.projLe_iff]
  apply Subtype.ext
  change (centralSupportSubspace N e).starProjection * z.1 =
    (centralSupportSubspace N e).starProjection
  rw [← starProjection_cornerSubspace_eq (isStarProjection_coe hz.isStarProjection)]
  refine (Submodule.projLe_starProjection_iff.mpr ?_).mul_eq
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_cornerSubspace z.1)
  rintro _ ⟨a, x, rfl⟩
  have hza : z.1 (a.1 (e.1 x)) = a.1 (z.1 (e.1 x)) :=
    (DFunLike.congr_fun (congrArg Subtype.val (hz.mul_comm a)) (e.1 x)).symm
  rw [SetLike.mem_coe, mem_cornerSubspace_iff, hza]
  exact congrArg a.1 (DFunLike.congr_fun (congrArg Subtype.val hze) x)

private lemma centralSupport_eq_of_murrayVonNeumannEquiv (N : VonNeumannAlgebra H) {e f : N}
    (_he : IsStarProjection e) (_hf : IsStarProjection f)
    (heq : StarProjection.MurrayVonNeumannEquiv e f) :
    centralSupport N e = centralSupport N f := by
  have hle_dir : ∀ {p q : N}, StarProjection.MurrayVonNeumannEquiv p q →
      StarProjection.ProjLe (centralSupport N q) (centralSupport N p) := by
    rintro p q ⟨v, rfl, rfl⟩
    let z : N := centralSupport N (star v * v)
    have hz : StarProjection.IsCentralStarProjection z :=
      isCentralStarProjection_centralSupport N (star v * v)
    have h1z : StarProjection.IsCentralStarProjection (1 - z) :=
      isCentralStarProjection_one_sub hz
    have h0 : star ((1 - z) * v) * ((1 - z) * v) = 0 := by
      calc star ((1 - z) * v) * ((1 - z) * v)
          = star v * ((1 - z) * (1 - z)) * v := by
            rw [star_mul, h1z.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = (1 - z) * (star v * v) := by
            rw [h1z.isStarProjection.isIdempotentElem.eq, h1z.mul_comm (star v), mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, mul_centralSupport_eq_self, sub_self]
    have hzv : z * v = v :=
      (sub_eq_zero.mp (by simpa [sub_mul] using star_mul_self_eq_zero.mp h0)).symm
    exact projLe_central_of_mul_eq_self N hz (by rw [← mul_assoc, hzv])
  exact (hle_dir heq.symm).antisymm
    (isCentralStarProjection_centralSupport N e).isStarProjection
    (isCentralStarProjection_centralSupport N f).isStarProjection (hle_dir heq)

private lemma centralSupport_mul_central (N : VonNeumannAlgebra H) {z e : N}
    (hz : StarProjection.IsCentralStarProjection z) :
    centralSupport N (z * e) = z * centralSupport N e := by
  have hzc := isCentralStarProjection_mul hz (isCentralStarProjection_centralSupport N e)
  have hle1 : StarProjection.ProjLe (centralSupport N (z * e)) (z * centralSupport N e) := by
    refine projLe_central_of_mul_eq_self N hzc ?_
    rw [mul_assoc, ← mul_assoc (centralSupport N e) z e, hz.mul_comm (centralSupport N e),
      mul_assoc z (centralSupport N e) e, ← mul_assoc z z,
      hz.isStarProjection.isIdempotentElem.eq, mul_centralSupport_eq_self N e]
  have hle2 : StarProjection.ProjLe (z * centralSupport N e) (centralSupport N (z * e)) := by
    let c : N := centralSupport N (z * e)
    have hc := isCentralStarProjection_centralSupport N (z * e)
    have hf : IsStarProjection (z * (1 - c)) :=
      hz.isStarProjection_mul hc.isStarProjection.one_sub
    have hzero : ∀ a : N, (z * (1 - c)) * a * e = 0 := fun a ↦ by
      have h1c := isCentralStarProjection_one_sub hc
      calc (z * (1 - c)) * a * e
          = a * ((1 - c) * (z * e)) := by
            rw [mul_assoc z (1 - c) a, ← h1c.mul_comm a, ← mul_assoc z a (1 - c),
              ← hz.mul_comm a, mul_assoc a z, mul_assoc a, h1c.mul_comm z, mul_assoc (1 - c)]
        _ = 0 := by
            rw [sub_mul, one_mul, mul_centralSupport_eq_self N (z * e), sub_self, mul_zero]
    have hsub : z * centralSupport N e - z * c * centralSupport N e = 0 := by
      simpa [mul_sub, sub_mul, mul_assoc] using
        mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero N hf hzero
    have heq := sub_eq_zero.mp hsub
    rw [StarProjection.projLe_iff, mul_assoc,
      ← hc.mul_comm (centralSupport N e), ← mul_assoc] at *
    exact heq.symm
  exact hle1.antisymm (isCentralStarProjection_centralSupport N (z * e)).isStarProjection
    hzc.isStarProjection hle2

private theorem generalized_projection_comparison (N : VonNeumannAlgebra H) {e f : N}
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    ∃ z : N, StarProjection.IsCentralStarProjection z ∧
      StarProjection.MurrayVonNeumannSubequiv (z * e) (z * f) ∧
      StarProjection.MurrayVonNeumannSubequiv ((1 - z) * f) ((1 - z) * e) := by
  let P : Set (Set N) := {S | (∀ v ∈ S, IsPartialIsometry v ∧
      StarProjection.ProjLe (star v * v) e ∧ StarProjection.ProjLe (v * star v) f) ∧
    S.Pairwise fun v w ↦ (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
      fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hv) hw hne) (fun h ↦ (hc hT₁).2 hv (h hw) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hpiS (v : S) : IsPartialIsometry v.1 := (hSP.1 v.1 v.2).1
  have horthS : ∀ v w : S, v ≠ w →
      (star v.1 * v.1) * (star w.1 * w.1) = 0 ∧ (v.1 * star v.1) * (w.1 * star w.1) = 0 :=
    fun v w hvw ↦ hSP.2 v.2 w.2 (Subtype.coe_ne_coe.mpr hvw)
  obtain ⟨W, hW_pi, _, hW_src_sum, hW_rng_sum, hW_mul_src, hW_rng_mul⟩ :=
    exists_sotSumPartialIsometry (fun v : S ↦ v.1) hpiS horthS
  have hW_le_e : StarProjection.ProjLe (star W * W) e := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext; ext x
    have h1 := hW_src_sum (e.1 x)
    have hterm (v : S) : (star v.1.1 * v.1.1) (e.1 x) = (star v.1.1 * v.1.1) x :=
      DFunLike.congr_fun (congrArg Subtype.val (hSP.1 v.1 v.2).2.1.mul_eq) x
    simp_rw [hterm] at h1; exact h1.unique (hW_src_sum x)
  have hW_le_f : StarProjection.ProjLe (W * star W) f := by
    rw [StarProjection.projLe_iff]; apply Subtype.ext; ext x
    have h1 := hW_rng_sum (f.1 x)
    have hterm (v : S) : (v.1.1 * star v.1.1) (f.1 x) = (v.1.1 * star v.1.1) x :=
      DFunLike.congr_fun (congrArg Subtype.val (hSP.1 v.1 v.2).2.2.mul_eq) x
    simp_rw [hterm] at h1; exact h1.unique (hW_rng_sum x)
  have hv_le_src (v : S) : (star W * W) * (star v.1 * v.1) = star v.1 * v.1 := by
    have h1 := congrArg star (hW_rng_mul v)
    simp only [star_mul, (hpiS v).isStarProjection_mul_star_self.isSelfAdjoint.star_eq] at h1
    have hs : star W * v.1 = star v.1 * v.1 := by
      calc star W * v.1 = (star W * (v.1 * star v.1)) * v.1 := by
            rw [mul_assoc, (hpiS v).mul_star_mul_self]
        _ = star v.1 * v.1 := by rw [h1]
    simpa [mul_assoc, hs] using congrArg (star W * ·) (hW_mul_src v)
  have hv_le_rng (v : S) : (W * star W) * (v.1 * star v.1) = v.1 * star v.1 := by
    have h1 := congrArg star (hW_rng_mul v)
    simp only [star_mul, (hpiS v).isStarProjection_mul_star_self.isSelfAdjoint.star_eq] at h1
    calc (W * star W) * (v.1 * star v.1)
        = W * star v.1 := by rw [mul_assoc, h1]
      _ = W * ((star v.1 * v.1) * star v.1) := by
          have h2 := congrArg star (hpiS v).mul_star_mul_self
          simpa [star_mul, mul_assoc] using congrArg (W * ·) h2.symm
      _ = v.1 * star v.1 := by rw [← mul_assoc, hW_mul_src v]
  let e' : N := e - star W * W
  let f' : N := f - W * star W
  have he' : IsStarProjection e' :=
    hW_le_e.isStarProjection_sub hW_pi.isStarProjection_star_mul_self he
  have hf' : IsStarProjection f' :=
    hW_le_f.isStarProjection_sub hW_pi.isStarProjection_mul_star_self hf
  have hzero : ∀ a : N, f' * a * e' = 0 := fun a ↦ by
    by_contra ha
    let T : N := f' * a * e'
    let u : N := ⟨T.1.polarFactor, N.polarFactor_mem T.2⟩
    have hu_src_eq : (star u * u).1 = T.1.kerᗮ.starProjection := by
      change star T.1.polarFactor * T.1.polarFactor = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        T.1.adjoint_polarFactor_comp_polarFactor]
    have hu_rng_eq : (u * star u).1 = T.1.range.topologicalClosure.starProjection := by
      change T.1.polarFactor * star T.1.polarFactor = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        T.1.polarFactor_comp_adjoint_polarFactor]
    have hu_pi : IsPartialIsometry u :=
      isPartialIsometry_of_isStarProjection_star_mul_self ⟨Subtype.ext <| by
        change (star u * u).1 * (star u * u).1 = (star u * u).1
        rw [hu_src_eq]; exact isStarProjection_starProjection.isIdempotentElem.eq,
        Subtype.ext <| by
        change star (star u * u).1 = (star u * u).1
        rw [hu_src_eq]; exact isStarProjection_starProjection.isSelfAdjoint.star_eq⟩
    have hu_ne : u ≠ 0 := fun hu0 ↦ ha <| Subtype.ext <| by
      have hu0' : T.1.polarFactor = 0 := congrArg Subtype.val hu0
      rw [← T.1.polarFactor_comp_modulus, hu0']
      simp
    have hu_src : StarProjection.ProjLe (star u * u) e' := by
      rw [StarProjection.projLe_iff]; apply Subtype.ext
      rw [MulMemClass.coe_mul, hu_src_eq,
        ← starProjection_cornerSubspace_eq (isStarProjection_coe he')]
      refine T.1.kerᗮ.starProjection_comp_starProjection_of_le ?_
      have horth := Submodule.orthogonal_le
        (show (cornerSubspace e'.1)ᗮ ≤ T.1.ker from fun x hx ↦ by
        have he'x : e'.1 x = 0 := by
          rw [← starProjection_cornerSubspace_eq (isStarProjection_coe he')]
          exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
            (cornerSubspace e'.1).zero_mem fun y hy ↦ by
              rw [sub_zero]; exact (Submodule.mem_orthogonal' _ _).mp hx y hy
        change (f'.1 * a.1) (e'.1 x) = 0; rw [he'x, map_zero])
      rwa [Submodule.orthogonal_orthogonal_eq_closure,
        (isClosed_cornerSubspace e'.1).submodule_topologicalClosure_eq] at horth
    have hu_rng : StarProjection.ProjLe (u * star u) f' := by
      rw [StarProjection.projLe_iff]; apply Subtype.ext
      rw [MulMemClass.coe_mul, hu_rng_eq,
        ← starProjection_cornerSubspace_eq (isStarProjection_coe hf')]
      refine T.1.range.topologicalClosure.starProjection_comp_starProjection_of_le
        (closure_minimal ?_ (isClosed_cornerSubspace f'.1))
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, mem_cornerSubspace_iff]
      change (f'.1 * (f'.1 * a.1 * e'.1)) x = (f'.1 * a.1 * e'.1) x
      rw [← mul_assoc, ← mul_assoc, (isStarProjection_coe hf').isIdempotentElem.eq]
    have hsrc0 : (star u * u) * (star W * W) = 0 := by
      rw [← hu_src.mul_eq, mul_assoc, hW_le_e.sub_mul hW_pi.isStarProjection_star_mul_self he,
        mul_zero]
    have hrng0 : (u * star u) * (W * star W) = 0 := by
      rw [← hu_rng.mul_eq, mul_assoc, hW_le_f.sub_mul hW_pi.isStarProjection_mul_star_self hf,
        mul_zero]
    have horth_uv (v : S) :
        (star u * u) * (star v.1 * v.1) = 0 ∧ (u * star u) * (v.1 * star v.1) = 0 :=
      ⟨by rw [← hv_le_src v, ← mul_assoc, hsrc0, zero_mul],
       by rw [← hv_le_rng v, ← mul_assoc, hrng0, zero_mul]⟩
    have hu_not_mem : u ∉ S := fun huS ↦ hu_ne (star_mul_self_eq_zero.mp <| by
      have h0 := (horth_uv ⟨u, huS⟩).1
      rwa [hu_pi.isStarProjection_star_mul_self.isIdempotentElem.eq] at h0)
    have hinsP : insert u S ∈ P := ⟨by
      rintro v (rfl | hvS)
      · exact ⟨hu_pi, hu_src.trans (by
            rw [StarProjection.projLe_iff, sub_mul, he.isIdempotentElem.eq, hW_le_e.mul_eq]),
          hu_rng.trans (by
            rw [StarProjection.projLe_iff, sub_mul, hf.isIdempotentElem.eq, hW_le_f.mul_eq])⟩
      · exact hSP.1 v hvS, by
      rintro v (rfl | hv) w (rfl | hw) hne
      · exact absurd rfl hne
      · exact horth_uv ⟨w, hw⟩
      · have h := horth_uv ⟨v, hv⟩
        exact ⟨StarProjection.mul_eq_zero_symm_of_isStarProjection
          hu_pi.isStarProjection_star_mul_self (hpiS ⟨v, hv⟩).isStarProjection_star_mul_self h.1,
          StarProjection.mul_eq_zero_symm_of_isStarProjection
          hu_pi.isStarProjection_mul_star_self (hpiS ⟨v, hv⟩).isStarProjection_mul_star_self h.2⟩
      · exact hSP.2 hv hw hne⟩
    exact hu_not_mem (hSmax hinsP (Set.subset_insert u S) (Set.mem_insert u S))
  let z : N := centralSupport N f'
  have hz := isCentralStarProjection_centralSupport N f'
  have h1z := isCentralStarProjection_one_sub hz
  have hzero' : ∀ a : N, e' * a * f' = 0 := fun a ↦ by
    simpa [star_mul, he'.isSelfAdjoint.star_eq, hf'.isSelfAdjoint.star_eq, mul_assoc] using
      congrArg star (hzero (star a))
  have he'z : z * e' = 0 :=
    (hz.mul_comm e') ▸ mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero N he' hzero'
  have hf'1z : (1 - z) * f' = 0 := by
    rw [sub_mul, one_mul, mul_centralSupport_eq_self N f', sub_self]
  have hze_eq : z * e = z * (star W * W) :=
    sub_eq_zero.mp (by simpa [e', mul_sub] using he'z)
  have h1zf_eq : (1 - z) * f = (1 - z) * (W * star W) :=
    sub_eq_zero.mp (by simpa [f', mul_sub] using hf'1z)
  refine ⟨z, hz, ?_, ?_⟩
  · rw [hze_eq]
    exact hz.murrayVonNeumannSubequiv_mul
      ⟨W * star W, hW_pi.isStarProjection_mul_star_self, hW_le_f, ⟨W, rfl, rfl⟩⟩
  · rw [h1zf_eq]
    exact h1z.murrayVonNeumannSubequiv_mul
      ⟨star W * W, hW_pi.isStarProjection_star_mul_self, hW_le_e, ⟨star W, by simp, by simp⟩⟩

private lemma isAbelianProjection_of_projLe {N : VonNeumannAlgebra H} {p q : N}
    (hp : StarProjection.IsAbelianProjection p) (hq : IsStarProjection q)
    (hle : StarProjection.ProjLe q p) : StarProjection.IsAbelianProjection q := by
  refine ⟨hq, fun x y ↦ ?_⟩
  have hqp : p * q = q := hle.mul_eq_right hq hp.isStarProjection
  have hwrap (a : N) : q * a * q = p * (q * a * q) * p := by
    rw [← mul_assoc p, ← mul_assoc p q, hqp, mul_assoc (q * a) q p, hle.mul_eq]
  rw [hwrap x, hwrap y]
  exact hp.corner_mul_comm (q * x * q) (q * y * q)

private lemma isAbelianProjection_of_murrayVonNeumannEquiv {N : VonNeumannAlgebra H} {p q : N}
    (hp : StarProjection.IsAbelianProjection p) (hq : IsStarProjection q)
    (heq : StarProjection.MurrayVonNeumannEquiv q p) : StarProjection.IsAbelianProjection q := by
  obtain ⟨v, hvq, hvp⟩ := heq
  have hv_pi := isPartialIsometry_of_isStarProjection_star_mul_self (hvq ▸ hq)
  have h1 : star v * (v * star v) = star v := by
    simpa [star_mul, mul_assoc] using congrArg star hv_pi.mul_star_mul_self
  have hrewrite (a : N) : q * a * q = star v * (p * (v * a * star v) * p) * v := by
    calc q * a * q = (star v * v) * a * (star v * v) := by rw [hvq]
      _ = star v * (v * a * star v) * v := by simp only [mul_assoc]
      _ = (star v * (v * star v)) * (v * a * star v) * ((v * star v) * v) := by
          rw [h1, hv_pi.mul_star_mul_self]
      _ = star v * (p * (v * a * star v) * p) * v := by rw [hvp]; simp only [mul_assoc]
  refine ⟨hq, fun x y ↦ ?_⟩
  have hstep (a b : N) : (star v * (p * (v * a * star v) * p) * v) *
      (star v * (p * (v * b * star v) * p) * v) =
      star v * ((p * (v * a * star v) * p) * (p * (v * b * star v) * p)) * v := by
    calc _ = star v * ((p * (v * a * star v) * p) * (v * star v) *
          (p * (v * b * star v) * p)) * v := by simp only [mul_assoc]
      _ = _ := by rw [hvp, mul_assoc (p * (v * a * star v)) p p,
          hp.isStarProjection.isIdempotentElem.eq]
  rw [hrewrite x, hrewrite y, hstep x y, hp.corner_mul_comm (v * x * star v) (v * y * star v),
    ← hstep y x]

private lemma centralSupport_mul_abelian_eq (N : VonNeumannAlgebra H) {q₀ q' : N}
    (hq₀ : StarProjection.IsAbelianProjection q₀) (hq' : IsStarProjection q')
    (hle : StarProjection.ProjLe q' q₀) :
    centralSupport N q' * q₀ = q' := by
  let c := centralSupport N q'
  have hc := isCentralStarProjection_centralSupport N q'
  have hq'_le : StarProjection.ProjLe q' (c * q₀) := by
    rw [StarProjection.projLe_iff, ← mul_assoc, (projLe_centralSupport N hq').mul_eq, hle.mul_eq]
  let r : N := c * q₀ - q'
  have hr : IsStarProjection r := hq'_le.isStarProjection_sub hq' (hc.isStarProjection_mul hq₀.1)
  have hr_le : StarProjection.ProjLe r q₀ := by
    rw [StarProjection.projLe_iff, sub_mul, mul_assoc, hq₀.1.isIdempotentElem.eq, hle.mul_eq]
  have hrq' : r * q' = 0 := by
    dsimp [r]; rw [sub_mul, mul_assoc, hle.mul_eq_right hq' hq₀.1,
      mul_centralSupport_eq_self N q', hq'.isIdempotentElem.eq, sub_self]
  have hzero : ∀ a : N, r * a * q' = 0 := fun a ↦ by
    have hq₀r : q₀ * r * q₀ = r := by rw [hr_le.mul_eq_right hr hq₀.1, hr_le.mul_eq]
    have hq₀q' : q₀ * q' * q₀ = q' := by rw [hle.mul_eq_right hq' hq₀.1, hle.mul_eq]
    calc r * a * q' = (q₀ * r * q₀) * (q₀ * a * q₀) * (q₀ * q' * q₀) := by
          rw [hq₀r, hq₀q', ← mul_assoc r (q₀ * a) q₀, ← mul_assoc r q₀ a, hr_le.mul_eq,
            mul_assoc (r * a) q₀ q', hle.mul_eq_right hq' hq₀.1]
      _ = (q₀ * r * q₀) * ((q₀ * q' * q₀) * (q₀ * a * q₀)) := by
          rw [mul_assoc, hq₀.corner_mul_comm a q']
      _ = (r * q') * (q₀ * a * q₀) := by rw [hq₀r, hq₀q', ← mul_assoc]
      _ = 0 := by rw [hrq', zero_mul]
  have hrc : r * c = 0 := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero N hr hzero
  have hrc_eq : r * c = r := by
    dsimp [r]; rw [sub_mul, mul_assoc, hc.mul_comm q₀, ← mul_assoc,
      hc.isStarProjection.isIdempotentElem.eq, (projLe_centralSupport N hq').mul_eq]
  rw [hrc_eq] at hrc
  exact sub_eq_zero.mp hrc

end CentralSupportAndComparison

/-! ### Type I Abelian Central-Support Decomposition -/

section TypeIAbelianDecomposition

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isCentralProjection_iff_star {M : VonNeumannAlgebra H} {z : M} :
    IsCentralProjection z ↔ StarProjection.IsCentralStarProjection z :=
  and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm

private lemma projLe_iff_star {M : VonNeumannAlgebra H} {p q : M} :
    ProjLe p q ↔ StarProjection.ProjLe p q := Iff.rfl

private lemma isAbelianProjection_iff_star {M : VonNeumannAlgebra H} {p : M} :
    IsAbelianProjection p ↔ StarProjection.IsAbelianProjection p := Iff.rfl

/-- **Abelian central-support decomposition for Type I concrete von Neumann algebras**
(Takesaki I, Theorem V.1.27, Step 1): given any nonzero central projection `z` in a Type
$\mathrm{I}$ concrete von Neumann algebra `M : VonNeumannAlgebra H`, there exist a nonzero
central projection `z' ≤ z` and a nonempty family `e : ι → M` of pairwise orthogonal, mutually
Murray–von Neumann equivalent, nonzero abelian projections with `e i ≤ z'`, `z' = projSupFamily e`,
strong-operator sum `HasSum (fun i ↦ (e i).1 x) (z'.1 x)` for all `x : H`, and common central
support `z'` (so no nonzero central subprojection of `z'` annihilates any `e i`). -/
theorem exists_central_projSupFamily_abelian_of_isTypeI {M : VonNeumannAlgebra H}
    (hM : M.IsTypeI) {z : M} (hz : IsCentralProjection z) (hz0 : z ≠ 0) :
    ∃ (z' : M) (ι : Type u) (_ : Nonempty ι) (e : ι → M),
      IsCentralProjection z' ∧
      z' ≠ 0 ∧
      ProjLe z' z ∧
      (∀ i, e i ≠ 0 ∧ IsAbelianProjection (e i) ∧ ProjLe (e i) z') ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (e i) (e j)) ∧
      z' = projSupFamily e ∧
      (∀ x : H, HasSum (fun i : ι ↦ ((e i : M) : H →L[ℂ] H) x) (((z' : M) : H →L[ℂ] H) x)) ∧
      (∀ (i : ι) (c : M), IsCentralProjection c → ProjLe c z' → c * e i = 0 → c = 0) := by
  have hz_star := isCentralProjection_iff_star.mp hz
  obtain ⟨p₀, hp₀_ne, hp₀_le_z, hp₀_ab_vna⟩ := hM z hz0 hz
  have hp₀_ab := isAbelianProjection_iff_star.mp hp₀_ab_vna
  have hp₀_proj := hp₀_ab.isStarProjection
  let c₀ : M := centralSupport M p₀
  have hc₀ := isCentralStarProjection_centralSupport M p₀
  have hc₀_le_z : StarProjection.ProjLe c₀ z := projLe_central_of_mul_eq_self M hz_star
    ((projLe_iff_star.mp hp₀_le_z).mul_eq_right hp₀_proj hz_star.isStarProjection)
  let P : Set (Set M) := {S |
    (∀ q ∈ S, IsStarProjection q ∧ StarProjection.MurrayVonNeumannEquiv q p₀) ∧
    S.Pairwise fun q₁ q₂ ↦ q₁ * q₂ = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun q ⟨T, hTc, hqT⟩ ↦ (hc hTc).1 q hqT,
      fun q₁ ⟨T₁, hT₁, hq₁⟩ q₂ ⟨T₂, hT₂, hq₂⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hq₁) hq₂ hne) (fun h ↦ (hc hT₁).2 hq₁ (h hq₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hins : insert p₀ S ∈ P :=
      ⟨by rintro q (rfl | hq)
          · exact ⟨hp₀_proj, StarProjection.murrayVonNeumannEquiv_refl hp₀_proj⟩
          · exact absurd (h ▸ hq) (Set.notMem_empty q),
       by rintro q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne <;> simp_all⟩
    exact (h ▸ hSmax hins (Set.subset_insert p₀ S) (Set.mem_insert p₀ S) : p₀ ∈ ∅)
  have hq_proj (q : S) : IsStarProjection q.1 := (hSP.1 q.1 q.2).1
  have hq_equiv (q : S) : StarProjection.MurrayVonNeumannEquiv q.1 p₀ := (hSP.1 q.1 q.2).2
  have hq_orth (q₁ q₂ : S) (hne : q₁ ≠ q₂) : q₁.1 * q₂.1 = 0 :=
    hSP.2 q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)
  let qsup : M := projSupFamily (fun q : S ↦ q.1)
  have hqsup_proj : IsStarProjection qsup := isStarProjection_projSupFamily _
  have hq_sum (x : H) : HasSum (fun q : S ↦ q.1.1 x) (qsup.1 x) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero_typeOne (fun q : S ↦ q.1) hq_proj hq_orth x
  have hq_cs (q : S) : centralSupport M q.1 = c₀ :=
    centralSupport_eq_of_murrayVonNeumannEquiv M (hq_proj q) hp₀_proj (hq_equiv q)
  have hq_le_c₀ (q : S) : StarProjection.ProjLe q.1 c₀ :=
    hq_cs q ▸ projLe_centralSupport M (hq_proj q)
  have hqsup_le_c₀ : StarProjection.ProjLe qsup c₀ := by
    rw [StarProjection.projLe_iff, hc₀.mul_comm qsup]
    refine Subtype.ext <| ContinuousLinearMap.ext fun x ↦ ?_
    have h1 : HasSum (fun q : S ↦ c₀.1 (q.1.1 x)) (c₀.1 (qsup.1 x)) :=
      (hq_sum x).map c₀.1.toLinearMap.toAddMonoidHom c₀.1.continuous
    have hterm (q : S) : c₀.1 (q.1.1 x) = q.1.1 x := DFunLike.congr_fun
      (congrArg Subtype.val (by rw [← hc₀.mul_comm q.1, (hq_le_c₀ q).mul_eq] : c₀ * q.1 = q.1)) x
    simp_rw [hterm] at h1
    exact h1.unique (hq_sum x)
  have hqsup_mul_q (q : S) : qsup * q.1 = q.1 := Subtype.ext <| ContinuousLinearMap.ext fun x ↦
    ((hq_sum (q.1.1 x)).unique (hasSum_single q fun q' hq' ↦ by
      change (q'.1 * q.1).1 x = 0; rw [hq_orth q' q hq']; simp)).trans
      (DFunLike.congr_fun (congrArg Subtype.val (hq_proj q).isIdempotentElem.eq) x)
  let r : M := c₀ - qsup
  have hr_proj : IsStarProjection r :=
    hqsup_le_c₀.isStarProjection_sub hqsup_proj hc₀.isStarProjection
  have hr_le_c₀ : StarProjection.ProjLe r c₀ := by
    rw [StarProjection.projLe_iff, sub_mul, hc₀.1.isIdempotentElem.eq, hqsup_le_c₀.mul_eq]
  have hr_mul_q (q : S) : r * q.1 = 0 := by
    rw [sub_mul, show c₀ * q.1 = q.1 by rw [← hc₀.mul_comm q.1, (hq_le_c₀ q).mul_eq],
      hqsup_mul_q q, sub_self]
  obtain ⟨z₁, hz₁, hsub1, hsub2⟩ := generalized_projection_comparison M hp₀_proj hr_proj
  have h1z₁ := isCentralStarProjection_one_sub hz₁
  let c₁ : M := (1 - z₁) * c₀
  have hc₁ := isCentralStarProjection_mul h1z₁ hc₀
  let c₂ : M := centralSupport M ((1 - z₁) * r)
  have hc₂ := isCentralStarProjection_centralSupport M ((1 - z₁) * r)
  have hc₂_le_c₁ : StarProjection.ProjLe c₂ c₁ := projLe_central_of_mul_eq_self M hc₁ <| by
    calc ((1 - z₁) * c₀) * ((1 - z₁) * r)
        = ((1 - z₁) * (1 - z₁)) * (c₀ * r) := by
          rw [mul_assoc (1 - z₁) c₀, ← mul_assoc c₀ (1 - z₁) r, h1z₁.mul_comm c₀]
          simp only [mul_assoc]
      _ = (1 - z₁) * r := by
          rw [h1z₁.1.isIdempotentElem.eq, hr_le_c₀.mul_eq_right hr_proj hc₀.1]
  have hc₂_le_1z₁ : StarProjection.ProjLe c₂ (1 - z₁) :=
    projLe_central_of_mul_eq_self M h1z₁ <| by
      rw [← mul_assoc, h1z₁.1.isIdempotentElem.eq]
  let z' : M := c₁ - c₂
  have hz'_proj : IsStarProjection z' := hc₂_le_c₁.isStarProjection_sub hc₂.1 hc₁.1
  have hz'_central : StarProjection.IsCentralStarProjection z' :=
    ⟨hz'_proj, fun a ↦ by rw [sub_mul, mul_sub, hc₁.mul_comm a, hc₂.mul_comm a]⟩
  have hz'_le_c₀ : StarProjection.ProjLe z' c₀ :=
    (show StarProjection.ProjLe z' c₁ by
      rw [StarProjection.projLe_iff, sub_mul, hc₁.1.isIdempotentElem.eq, hc₂_le_c₁.mul_eq]).trans
      (projLe_mul_central h1z₁ hc₀.1)
  have hz'_ne : z' ≠ 0 := fun hz'0 ↦ by
    obtain ⟨r', hr', hr'_le, hr'_eq⟩ := hsub2
    have h1z₁_r := h1z₁.isStarProjection_mul hr_proj
    have h1z₁_p₀ := h1z₁.isStarProjection_mul hp₀_proj
    have hr'_cs : centralSupport M r' = (1 - z₁) * c₀ :=
      (centralSupport_eq_of_murrayVonNeumannEquiv M h1z₁_r hr' hr'_eq).symm.trans
        (sub_eq_zero.mp hz'0).symm
    have hr'_eq_p₀ : r' = (1 - z₁) * p₀ := by
      have hle_p₀ : StarProjection.ProjLe r' p₀ := hr'_le.trans (projLe_mul_central h1z₁ hp₀_proj)
      rw [← centralSupport_mul_abelian_eq M hp₀_ab hr' hle_p₀, hr'_cs, mul_assoc,
        mul_centralSupport_eq_self M p₀]
    have hsub2_rev := (hr'_eq_p₀ ▸ hr'_eq).symm.murrayVonNeumannSubequiv h1z₁_r
    have hz1z : z₁ * (1 - z₁) = 0 := by
      rw [mul_sub, mul_one, hz₁.1.isIdempotentElem.eq, sub_self]
    have h_orth (a : M) : (z₁ * a) * ((1 - z₁) * a) = 0 := by
      calc (z₁ * a) * ((1 - z₁) * a)
          = (z₁ * (1 - z₁)) * (a * a) := by
            rw [mul_assoc z₁ a, ← mul_assoc a (1 - z₁) a, h1z₁.mul_comm a]; simp only [mul_assoc]
        _ = 0 := by rw [hz1z, zero_mul]
    have hsub_tot : StarProjection.MurrayVonNeumannSubequiv p₀ r := by
      have hadd := hsub1.add (hz₁.isStarProjection_mul hp₀_proj) h1z₁_p₀
        (hz₁.isStarProjection_mul hr_proj) h1z₁_r (h_orth p₀) (h_orth r) hsub2_rev
      rwa [← add_mul, ← add_mul, add_sub_cancel, one_mul, one_mul] at hadd
    obtain ⟨s, hs_proj, hs_le_r, hps⟩ := hsub_tot
    have hs_not_mem : s ∉ S := fun hsS ↦ hp₀_ne <|
      (StarProjection.murrayVonNeumannEquiv_zero_right_iff hp₀_proj).mp
        (((hs_le_r.mul_eq_right hs_proj hr_proj).symm.trans (hr_mul_q ⟨s, hsS⟩)) ▸ hps)
    have hs_orth (q : M) (hqS : q ∈ S) : s * q = 0 := by
      rw [← hs_le_r.mul_eq, mul_assoc, hr_mul_q ⟨q, hqS⟩, mul_zero]
    have hinsP : insert s S ∈ P := ⟨by
      rintro q (rfl | hqS)
      · exact ⟨hs_proj, hps.symm⟩
      · exact hSP.1 q hqS, by
      rintro q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne
      · exact absurd rfl hne
      · exact hs_orth q₂ hq₂
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          hs_proj (hq_proj ⟨q₁, hq₁⟩) (hs_orth q₁ hq₁)
      · exact hSP.2 hq₁ hq₂ hne⟩
    exact hs_not_mem (hSmax hinsP (Set.subset_insert s S) (Set.mem_insert s S))
  have hz'_mul_qsup : z' * qsup = z' := by
    have hc₁r : c₁ * r = (1 - z₁) * r := by
      rw [mul_assoc, hr_le_c₀.mul_eq_right hr_proj hc₀.1]
    have hc₂r : c₂ * r = (1 - z₁) * r := by
      rw [← hc₂_le_1z₁.mul_eq, mul_assoc, mul_centralSupport_eq_self M ((1 - z₁) * r)]
    have hz'_mul_r : z' * r = 0 := by dsimp [z']; rw [sub_mul, hc₁r, hc₂r, sub_self]
    rw [show qsup = c₀ - r by dsimp [r]; abel, mul_sub, hz'_le_c₀.mul_eq, hz'_mul_r, sub_zero]
  let e : S → M := fun i ↦ z' * i.1
  have he_cs (i : S) : centralSupport M (e i) = z' := by
    dsimp [e]; rw [centralSupport_mul_central M hz'_central, hq_cs i, hz'_le_c₀.mul_eq]
  have he_sum (x : H) : HasSum (fun i : S ↦ (e i).1 x) (z'.1 x) := by
    have h1 : HasSum (fun i : S ↦ z'.1 (i.1.1 x)) (z'.1 (qsup.1 x)) :=
      (hq_sum x).map z'.1.toLinearMap.toAddMonoidHom z'.1.continuous
    have hterm (i : S) : z'.1 (i.1.1 x) = (e i).1 x := rfl
    have hzq : z'.1 (qsup.1 x) = z'.1 x :=
      DFunLike.congr_fun (congrArg Subtype.val hz'_mul_qsup) x
    simp_rw [hterm, hzq] at h1; exact h1
  have he_proj (i : S) : IsStarProjection (e i) := hz'_central.isStarProjection_mul (hq_proj i)
  have he_orth (i j : S) (hij : i ≠ j) : e i * e j = 0 := by
    dsimp [e]; rw [mul_assoc z' i.1, ← mul_assoc i.1 z' j.1, hz'_central.mul_comm i.1,
      mul_assoc z' i.1 j.1, ← mul_assoc z' z', hz'_proj.isIdempotentElem.eq,
      hq_orth i j hij, mul_zero]
  refine ⟨z', S, hS_ne.to_subtype, e, isCentralProjection_iff_star.mpr hz'_central, hz'_ne,
    projLe_iff_star.mpr (hz'_le_c₀.trans hc₀_le_z), ?_, he_orth, ?_, ?_, he_sum, ?_⟩
  · intro i
    refine ⟨fun hei0 ↦ hz'_ne ?_, ?_, projLe_iff_star.mpr (projLe_mul_central_left hz'_central)⟩
    · rw [← he_cs i, hei0, (centralSupport_eq_zero_iff M 0).mpr rfl]
    · exact isAbelianProjection_iff_star.mpr (isAbelianProjection_of_projLe
        (isAbelianProjection_of_murrayVonNeumannEquiv hp₀_ab (hq_proj i) (hq_equiv i))
        (he_proj i) (projLe_mul_central hz'_central (hq_proj i)))
  · intro i j
    exact hz'_central.murrayVonNeumannEquiv_mul
      ((hq_equiv i).trans (hq_proj i) hp₀_proj (hq_proj j) (hq_equiv j).symm)
  · apply Subtype.ext; ext x
    exact (he_sum x).unique
      (projSupFamily_hasSum_of_pairwise_mul_eq_zero_typeOne e he_proj he_orth x)
  · intro i c hc_vna hcz'_vna hcei
    have hc := isCentralProjection_iff_star.mp hc_vna
    have hcz' := projLe_iff_star.mp hcz'_vna
    have hzero : ∀ a : M, c * a * e i = 0 := fun a ↦ by
      rw [← hc.mul_comm a, mul_assoc, hcei, mul_zero]
    have hcs0 := mul_centralSupport_eq_zero_of_forall_mul_mul_eq_zero M hc.1 hzero
    rwa [he_cs i, hcz'.mul_eq] at hcs0

end TypeIAbelianDecomposition

end VonNeumannAlgebra
