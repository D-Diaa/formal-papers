/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.BrehmerDilation
public import PaperLib.Analysis.OperatorDilation.HardyMultidisk

/-!
# Defect Operators, Tail Defect Series, and Beurling Decomposition

This module develops the defect operator, defect space, tail defect operators, and Beurling-type
wandering subspace decomposition for commuting Brehmer-positive contraction families and doubly
commuting isometries on a Hilbert space:

1. **Defect operator and defect space**: for commuting Brehmer-positive `T : ι → H →L[𝕜] H`,
   Vigier's theorem yields `defectSq T = SOT-lim_F brehmerDefect T F` (`0 ≤ defectSq T ≤ 1`),
   `defectOp T = (defectSq T).posSqrt`, and `defectSpace T = (defectOp T).range.topologicalClosure`,
   with unitary conjugation invariance, cofinal convergence along `Finset.range n`, and
   preservation of `‖defectOp T x‖` under minimal isometric dilations.
2. **Tail defect operators and series**: for `T : ℕ → H →L[𝕜] H`, `tailDefect T n` is the
   SOT-limit as `m → ∞` of `brehmerDefect T (Finset.Ico n m)`, forming a monotone sequence from
   `defectSq T` up to `1`, satisfying the `n`-step recursion via `X ↦ T i ∘L X ∘L (T i)†`, and
   for pure `T` admitting unconditional SOT series expansions in `T^α D_{T*}^2 (T*)^α`.
3. **Doubly commuting isometries and Beurling decomposition**: for doubly commuting isometries
   `V : ι → H →L[𝕜] H`, `defectSq V = defectOp V` is the orthogonal projection onto
   `defectSpace V = ⨅ i, (V i)†.ker`, the subspaces `V^α (defectSpace V)` form an orthogonal
   family, and `H` decomposes orthogonally into joint-reducing subspaces `beurlingSubspace V`
   (of Beurling type) and `(beurlingSubspace V)ᗮ` (with trivial defect space). Over `ℂ`,
   `beurlingModelIsometry` identifies `beurlingSubspace V` with `HardySpace ι (defectSpace V)`,
   characterizing `IsBeurlingType V` via unitary equivalence with `HardyMultidisk.coordShift`.

## Main declarations

* `OperatorDilation.defectSq`, `OperatorDilation.defectOp`, `OperatorDilation.defectSpace`,
  `OperatorDilation.tendsto_brehmerDefect_defectSq`, `OperatorDilation.eq_defectSq_of_tendsto`,
  `OperatorDilation.norm_defectOp_apply_sq`,
  `OperatorDilation.defectSpace_eq_ker_defectSq_orthogonal`,
  `OperatorDilation.tendsto_brehmerDefect_range_defectSq`,
  `OperatorDilation.norm_defectOp_minimalDilation_eq`.
* `OperatorDilation.tailDefect`, `OperatorDilation.tendsto_brehmerDefect_Ico_tailDefect`,
  `OperatorDilation.tailDefect_zero`, `OperatorDilation.tailDefect_monotone`,
  `OperatorDilation.tailDefect_eq_sub_tailDefect_succ`,
  `OperatorDilation.defectSq_eq_sum_powerset_tailDefect`,
  `OperatorDilation.hasSum_tailDefect_apply`,
  `OperatorDilation.exists_sotLimit_tailDefect_and_hasSum`,
  `OperatorDilation.tendsto_tailDefect_one_iff_hasSum_norm_sq`.
* `OperatorDilation.defectSq_eq_starProjection_of_isDoublyCommuting_isometry`,
  `OperatorDilation.defectOp_eq_defectSq_of_isDoublyCommuting_isometry`,
  `OperatorDilation.defectSpace_eq_iInf_ker_adjoint`, `OperatorDilation.beurlingSubspace`,
  `OperatorDilation.IsBeurlingType`, `OperatorDilation.orthogonalFamily_monomialOp_defectSpace`,
  `OperatorDilation.beurling_decomposition`.
* `OperatorDilation.beurlingModelIsometry`,
  `OperatorDilation.isBeurlingType_iff_exists_unitary_coordShift`,
  `OperatorDilation.IsBeurlingType.hasSum_norm_defectOp_sq`,
  `OperatorDilation.IsBeurlingType.isPure`,
  `OperatorDilation.isBeurlingType_coordShift`, `OperatorDilation.defectSpace_coordShift`.
-/

public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

namespace OperatorDilation

section DefectOperator

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma one_comp_eq (A : H →L[𝕜] H) : (1 : H →L[𝕜] H) ∘L A = A := one_mul A

private lemma norm_pow_le_one' {A : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) (n : ℕ) : ‖A ^ n‖ ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]; exact norm_id_le
  | succ k ih =>
    rw [pow_succ]
    exact (opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (A ^ k), norm_nonneg A])

private lemma isCommutingContraction_of_isometry_comm {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hcomm : ∀ i j, V i ∘L V j = V j ∘L V i) :
    IsCommutingContraction V :=
  isCommutingContraction_iff.mpr
    ⟨fun i ↦ opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul, (hiso i).norm_map_of_map_zero (map_zero _)], hcomm⟩

private lemma opNorm_le_one_of_nonneg_le_one {A : H →L[𝕜] H} (h0 : 0 ≤ A) (h1 : A ≤ 1) :
    ‖A‖ ≤ 1 := by
  refine (nonneg_iff_isPositive.mp h0).opNorm_le_of_re_inner_le zero_le_one fun y ↦ ?_
  have hsub : 0 ≤ RCLike.re ⟪((1 : H →L[𝕜] H) - A) y, y⟫_𝕜 := (le_def.mp h1).re_inner_nonneg_left y
  simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] at hsub
  linarith

variable [CompleteSpace H]

private lemma isCommutingContraction_congr {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*}
    (T : ι → H →L[𝕜] H) :
    IsCommutingContraction (fun i ↦ e.conjStarAlgEquiv (T i)) ↔ IsCommutingContraction T :=
  ⟨fun h ↦ by convert h.conj e.symm using 1; ext i x; simp, fun h ↦ h.conj e⟩

/-- The **squared defect operator** `D_{T*}^2 = SOT-lim_F Δ_F(T)` of a commuting Brehmer-positive
contraction family `T : ι → H →L[𝕜] H`, defaulting to `0` otherwise. -/
noncomputable def defectSq {ι : Type*} (T : ι → H →L[𝕜] H) : H →L[𝕜] H := by
  classical
  exact if h : IsCommutingContraction T ∧ IsBrehmerPositive T then
    (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
      (h.2.antitone (isCommutingContraction_iff.mp h.1).2)
      (isBrehmerPositive_iff.mp h.2)).choose
  else 0

/-- The **defect operator** `D_{T*} = (D_{T*}^2)^{1/2}` of a family `T : ι → H →L[𝕜] H`. -/
noncomputable def defectOp {ι : Type*} (T : ι → H →L[𝕜] H) : H →L[𝕜] H := (defectSq T).posSqrt

/-- The **defect space** `𝒟_{T*} = closure (range D_{T*})` of a family `T : ι → H →L[𝕜] H`. -/
noncomputable def defectSpace {ι : Type*} (T : ι → H →L[𝕜] H) : Submodule 𝕜 H :=
  (defectOp T).range.topologicalClosure

theorem defectOp_def {ι : Type*} (T : ι → H →L[𝕜] H) : defectOp T = (defectSq T).posSqrt := by rfl

theorem defectSpace_def {ι : Type*} (T : ι → H →L[𝕜] H) :
    defectSpace T = (defectOp T).range.topologicalClosure := by rfl

/-- The defect space is closed in `H`. -/
theorem isClosed_defectSpace {ι : Type*} (T : ι → H →L[𝕜] H) :
    IsClosed (defectSpace T : Set H) := Submodule.isClosed_topologicalClosure _

instance completeSpace_defectSpace {ι : Type*} (T : ι → H →L[𝕜] H) :
    CompleteSpace (defectSpace T) := (isClosed_defectSpace T).completeSpace_coe

/-- For a commuting Brehmer-positive family `T`, `brehmerDefect T F` converges strongly to
`defectSq T` along `Finset ι`. -/
theorem tendsto_brehmerDefect_defectSq {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (x : H) :
    Tendsto (fun F : Finset ι ↦ brehmerDefect T F x) atTop (𝓝 (defectSq T x)) := by
  classical
  unfold defectSq; split_ifs with h
  · exact (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
      (h.2.antitone (isCommutingContraction_iff.mp h.1).2)
      (isBrehmerPositive_iff.mp h.2)).choose_spec.2.1 x
  · exact absurd ⟨hT, hB⟩ h

/-- Uniqueness of `defectSq T` as the strong operator limit of `brehmerDefect T F`. -/
theorem eq_defectSq_of_tendsto {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) {L : H →L[𝕜] H}
    (hL : ∀ x, Tendsto (fun F : Finset ι ↦ brehmerDefect T F x) atTop (𝓝 (L x))) :
    L = defectSq T := by
  classical
  exact ContinuousLinearMap.ext fun x ↦
    tendsto_nhds_unique (hL x) (tendsto_brehmerDefect_defectSq hT hB x)

/-- `defectSq T` is nonnegative in the Loewner order. -/
theorem defectSq_nonneg {ι : Type*} (T : ι → H →L[𝕜] H) : 0 ≤ defectSq T := by
  classical
  unfold defectSq; split_ifs with h
  · exact (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
      (h.2.antitone (isCommutingContraction_iff.mp h.1).2)
      (isBrehmerPositive_iff.mp h.2)).choose_spec.2.2.2
  · exact le_refl 0

/-- For a commuting Brehmer-positive family `T`, `defectSq T ≤ brehmerDefect T F`. -/
theorem defectSq_le_brehmerDefect {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (F : Finset ι) :
    defectSq T ≤ brehmerDefect T F := by
  classical
  unfold defectSq; split_ifs with h
  · exact (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
      (h.2.antitone (isCommutingContraction_iff.mp h.1).2)
      (isBrehmerPositive_iff.mp h.2)).choose_spec.2.2.1 F
  · exact absurd ⟨hT, hB⟩ h

/-- `defectSq T` is bounded above by the identity operator `1`. -/
theorem defectSq_le_one {ι : Type*} (T : ι → H →L[𝕜] H) : defectSq T ≤ 1 := by
  classical
  by_cases h : IsCommutingContraction T ∧ IsBrehmerPositive T
  · simpa only [brehmerDefect_empty] using defectSq_le_brehmerDefect h.1 h.2 ∅
  · unfold defectSq; split_ifs; exact nonneg_iff_isPositive.mpr isPositive_one

/-- `defectSq T` is self-adjoint. -/
theorem isSelfAdjoint_defectSq {ι : Type*} (T : ι → H →L[𝕜] H) : IsSelfAdjoint (defectSq T) :=
  (nonneg_iff_isPositive.mp (defectSq_nonneg T)).isSelfAdjoint

/-- `defectOp T` is nonnegative in the Loewner order. -/
theorem defectOp_nonneg {ι : Type*} (T : ι → H →L[𝕜] H) : 0 ≤ defectOp T :=
  posSqrt_nonneg (defectSq T)

/-- `defectOp T` is self-adjoint. -/
theorem isSelfAdjoint_defectOp {ι : Type*} (T : ι → H →L[𝕜] H) : IsSelfAdjoint (defectOp T) :=
  isSelfAdjoint_posSqrt (defectSq T)

/-- `defectOp T` is its own adjoint. -/
@[simp]
theorem adjoint_defectOp {ι : Type*} (T : ι → H →L[𝕜] H) : (defectOp T)† = defectOp T :=
  adjoint_posSqrt (defectSq T)

/-- The square of `defectOp T` equals `defectSq T`. -/
@[simp]
theorem defectOp_comp_defectOp {ι : Type*} (T : ι → H →L[𝕜] H) :
    defectOp T ∘L defectOp T = defectSq T := posSqrt_comp_posSqrt (defectSq_nonneg T)

/-- Quadratic form identity: `‖defectOp T x‖² = re ⟪defectSq T x, x⟫` for every `x : H`. -/
theorem norm_defectOp_apply_sq {ι : Type*} (T : ι → H →L[𝕜] H) (x : H) :
    ‖defectOp T x‖ ^ 2 = RCLike.re ⟪defectSq T x, x⟫_𝕜 :=
  norm_posSqrt_apply_sq (defectSq_nonneg T) x

/-- The defect space equals the orthogonal complement of `ker (defectSq T)`. -/
theorem defectSpace_eq_ker_defectSq_orthogonal {ι : Type*} (T : ι → H →L[𝕜] H) :
    defectSpace T = (defectSq T).kerᗮ := topologicalClosure_range_posSqrt (defectSq_nonneg T)

/-- Conjugation by a linear isometric equivalence commutes with `defectSq`. -/
theorem defectSq_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} (T : ι → H →L[𝕜] H) :
    defectSq (fun i ↦ e.conjStarAlgEquiv (T i)) = e.conjStarAlgEquiv (defectSq T) := by
  classical
  by_cases h : IsCommutingContraction T ∧ IsBrehmerPositive T
  · refine (eq_defectSq_of_tendsto (h.1.conj e) ((isBrehmerPositive_congr e T).mpr h.2)
      fun x ↦ ?_).symm
    have heq : (fun F : Finset ι ↦ brehmerDefect (fun i ↦ e.conjStarAlgEquiv (T i)) F x) =
        fun F : Finset ι ↦ e (brehmerDefect T F (e.symm x)) := by
      ext F; rw [brehmerDefect_conj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    rw [heq, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact (e.continuous.tendsto _).comp (tendsto_brehmerDefect_defectSq h.1 h.2 (e.symm x))
  · have h' : ¬ (IsCommutingContraction (fun i ↦ e.conjStarAlgEquiv (T i)) ∧
        IsBrehmerPositive (fun i ↦ e.conjStarAlgEquiv (T i))) := by
      rwa [isCommutingContraction_congr e T, isBrehmerPositive_congr e T]
    unfold defectSq; split_ifs; exact (map_zero e.conjStarAlgEquiv).symm

/-- Conjugation by a linear isometric equivalence commutes with `defectOp`. -/
theorem defectOp_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} (T : ι → H →L[𝕜] H) :
    defectOp (fun i ↦ e.conjStarAlgEquiv (T i)) = e.conjStarAlgEquiv (defectOp T) := by
  rw [defectOp_def, defectSq_conj, LinearIsometryEquiv.conjStarAlgEquiv_apply,
    posSqrt_conj e (defectSq_nonneg T)]; rfl

/-- Conjugation by a linear isometric equivalence maps `defectSpace T` onto the defect space of the
conjugated family. -/
theorem defectSpace_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} (T : ι → H →L[𝕜] H) :
    defectSpace (fun i ↦ e.conjStarAlgEquiv (T i)) = (defectSpace T).map e.toLinearMap := by
  have hrange : (defectOp (fun i ↦ e.conjStarAlgEquiv (T i))).range =
      (defectOp T).range.map e.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, defectOp_conj, coe_coe,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact ⟨by rintro ⟨x, rfl⟩; exact ⟨defectOp T (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, by simp⟩⟩
  rw [defectSpace_def, defectSpace_def, hrange]
  exact SetLike.coe_injective (e.toHomeomorph.image_closure _).symm

/-- For a commuting Brehmer-positive sequence `T : ℕ → H →L[𝕜] H`,
`brehmerDefect T (Finset.range n)` converges strongly to `defectSq T`. -/
theorem tendsto_brehmerDefect_range_defectSq {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (x : H) :
    Tendsto (fun n ↦ brehmerDefect T (Finset.range n) x) atTop (𝓝 (defectSq T x)) :=
  (tendsto_brehmerDefect_defectSq hT hB x).comp <| Filter.tendsto_atTop_atTop.mpr fun F ↦
    ⟨F.sup id + 1, fun _ hn _ hk ↦
      Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk) hn)⟩

/-- For a minimal isometric dilation `(j, V)` (with commuting Brehmer-positive `V`) of a commuting
Brehmer-positive family `T`, the compression of `defectSq V` to `H` equals `defectSq T`. -/
theorem defectSq_compression_minimalDilation_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T)
    {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K} (hV : IsMinimalIsometricDilation T j V)
    (hVc : IsCommutingContraction V) (hBV : IsBrehmerPositive V) :
    (defectSq V).compression j.toContinuousLinearMap = defectSq T := by
  have hfin : ∀ (F : Finset ι) (x y : H),
      ⟪brehmerDefect V F (j x), j y⟫_𝕜 = ⟪brehmerDefect T F x, y⟫_𝕜 := fun F x y ↦ by
    rw [brehmerDefect_def, brehmerDefect_def, sum_apply, sum_apply, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    simp only [smul_apply, comp_apply, inner_smul_left]; congr 1
    rw [← adjoint_inner_right (subsetOp V G), ← adjoint_inner_right (subsetOp T G),
      subsetOp_def, subsetOp_def,
      IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed
        (isCommutingContraction_iff.mp hT).2 hV,
      IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed
        (isCommutingContraction_iff.mp hT).2 hV, j.inner_map_map]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
  rw [← inner_conj_symm, inner_compression_apply, inner_conj_symm]
  exact tendsto_nhds_unique
    (((tendsto_brehmerDefect_defectSq hVc hBV (j x)).inner tendsto_const_nhds).congr
      fun F ↦ hfin F x y)
    ((tendsto_brehmerDefect_defectSq hT hB x).inner tendsto_const_nhds)

/-- A minimal isometric dilation `(j, V)` (with commuting Brehmer-positive `V`) of a commuting
Brehmer-positive family `T` preserves defect norms: `‖defectOp V (j x)‖ = ‖defectOp T x‖`. -/
theorem norm_defectOp_minimalDilation_eq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T)
    {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K} (hV : IsMinimalIsometricDilation T j V)
    (hVc : IsCommutingContraction V) (hBV : IsBrehmerPositive V) (x : H) :
    ‖defectOp V (j x)‖ = ‖defectOp T x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_defectOp_apply_sq, norm_defectOp_apply_sq,
    ← defectSq_compression_minimalDilation_eq hT hB hV hVc hBV,
    ← inner_conj_symm (x := ((defectSq V).compression j.toContinuousLinearMap) x),
    inner_compression_apply, inner_conj_symm]; rfl

end DefectOperator

section TailDefect

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma subsetOp_insert_pow {T : ℕ → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) {G : Finset ℕ} {j : ℕ} (hj : j ∉ G) (r : ℕ) :
    subsetOp T (insert j G) ^ r = (T j ^ r) ∘L (subsetOp T G ^ r) := by
  rw [subsetOp_insert hcomm hj]
  exact (show Commute (T j) (subsetOp T G) by
    rw [subsetOp_def, ← monomialOp_single_one T j]; exact monomialOp_comm hcomm _ _).mul_pow r

variable [CompleteSpace H]

private lemma antitone_brehmerDefect_Ico {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (n : ℕ) :
    Antitone (fun m ↦ brehmerDefect T (Finset.Ico n m)) :=
  fun _ _ hle ↦ hB.antitone (isCommutingContraction_iff.mp hT).2 (Finset.Ico_subset_Ico_right hle)

/-- The `n`-th **tail defect operator**
`𝔗_{(n}(T) = SOT-lim_{m → ∞} brehmerDefect T (Finset.Ico n m)` of `T : ℕ → H →L[𝕜] H`. -/
noncomputable def tailDefect (T : ℕ → H →L[𝕜] H) (n : ℕ) : H →L[𝕜] H := by
  classical
  exact if h : IsCommutingContraction T ∧ IsBrehmerPositive T then
    (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
      (antitone_brehmerDefect_Ico h.1 h.2 n)
      (fun m ↦ isBrehmerPositive_iff.mp h.2 (Finset.Ico n m))).choose
  else 0

/-- For a commuting Brehmer-positive sequence `T`, `brehmerDefect T (Finset.Ico n m)` converges
strongly to `tailDefect T n` as `m → ∞`. -/
theorem tendsto_brehmerDefect_Ico_tailDefect {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (n : ℕ) (x : H) :
    Tendsto (fun m ↦ brehmerDefect T (Finset.Ico n m) x) atTop (𝓝 (tailDefect T n x)) := by
  classical
  unfold tailDefect; split_ifs with h
  · exact (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
      (antitone_brehmerDefect_Ico h.1 h.2 n)
      (fun m ↦ isBrehmerPositive_iff.mp h.2 (Finset.Ico n m))).choose_spec.2.1 x
  · exact absurd ⟨hT, hB⟩ h

/-- Uniqueness of `tailDefect T n` as the SOT limit of `brehmerDefect T (Finset.Ico n m)`. -/
theorem eq_tailDefect_of_tendsto {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (n : ℕ) {L : H →L[𝕜] H}
    (hL : ∀ x, Tendsto (fun m ↦ brehmerDefect T (Finset.Ico n m) x) atTop (𝓝 (L x))) :
    L = tailDefect T n :=
  ContinuousLinearMap.ext fun x ↦
    tendsto_nhds_unique (hL x) (tendsto_brehmerDefect_Ico_tailDefect hT hB n x)

/-- The `0`-th tail defect operator coincides with `defectSq T`. -/
@[simp]
theorem tailDefect_zero (T : ℕ → H →L[𝕜] H) : tailDefect T 0 = defectSq T := by
  classical
  by_cases h : IsCommutingContraction T ∧ IsBrehmerPositive T
  · refine (eq_tailDefect_of_tendsto h.1 h.2 0 fun x ↦ ?_).symm
    simpa only [Nat.Ico_zero_eq_range] using tendsto_brehmerDefect_range_defectSq h.1 h.2 x
  · unfold tailDefect defectSq; split_ifs; rfl

/-- `tailDefect T n` is nonnegative in the Loewner order. -/
theorem tailDefect_nonneg (T : ℕ → H →L[𝕜] H) (n : ℕ) : 0 ≤ tailDefect T n := by
  classical
  unfold tailDefect; split_ifs with h
  · exact (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
      (antitone_brehmerDefect_Ico h.1 h.2 n)
      (fun m ↦ isBrehmerPositive_iff.mp h.2 (Finset.Ico n m))).choose_spec.2.2.2
  · exact le_refl 0

/-- `tailDefect T n` is bounded above by `1`. -/
theorem tailDefect_le_one (T : ℕ → H →L[𝕜] H) (n : ℕ) : tailDefect T n ≤ 1 := by
  classical
  unfold tailDefect; split_ifs with h
  · simpa only [Finset.Ico_self, brehmerDefect_empty] using
      (exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (R := H →L[𝕜] H))
        (antitone_brehmerDefect_Ico h.1 h.2 n)
        (fun m ↦ isBrehmerPositive_iff.mp h.2 (Finset.Ico n m))).choose_spec.2.2.1 n
  · exact nonneg_iff_isPositive.mpr isPositive_one

/-- `tailDefect T n` is self-adjoint. -/
theorem isSelfAdjoint_tailDefect (T : ℕ → H →L[𝕜] H) (n : ℕ) : IsSelfAdjoint (tailDefect T n) :=
  (nonneg_iff_isPositive.mp (tailDefect_nonneg T n)).isSelfAdjoint

/-- For a commuting Brehmer-positive sequence `T`, `n ↦ tailDefect T n` is monotone. -/
theorem tailDefect_monotone {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) :
    Monotone (tailDefect T) := fun _ _ hle ↦
  le_of_tendsto_pointwise (Filter.Eventually.of_forall fun _ ↦
      hB.antitone (isCommutingContraction_iff.mp hT).2 (Finset.Ico_subset_Ico_left hle))
    (tendsto_brehmerDefect_Ico_tailDefect hT hB _) (tendsto_brehmerDefect_Ico_tailDefect hT hB _)

/-- Conjugation by a linear isometric equivalence commutes with `tailDefect`. -/
theorem tailDefect_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') (T : ℕ → H →L[𝕜] H) (n : ℕ) :
    tailDefect (fun i ↦ e.conjStarAlgEquiv (T i)) n = e.conjStarAlgEquiv (tailDefect T n) := by
  classical
  by_cases h : IsCommutingContraction T ∧ IsBrehmerPositive T
  · refine (eq_tailDefect_of_tendsto (h.1.conj e) ((isBrehmerPositive_congr e T).mpr h.2) n
      fun x ↦ ?_).symm
    have heq : (fun m ↦ brehmerDefect (fun i ↦ e.conjStarAlgEquiv (T i)) (Finset.Ico n m) x) =
        fun m ↦ e (brehmerDefect T (Finset.Ico n m) (e.symm x)) := by
      ext m; rw [brehmerDefect_conj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    rw [heq, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact (e.continuous.tendsto _).comp (tendsto_brehmerDefect_Ico_tailDefect h.1 h.2 n (e.symm x))
  · have h' : ¬ (IsCommutingContraction (fun i ↦ e.conjStarAlgEquiv (T i)) ∧
        IsBrehmerPositive (fun i ↦ e.conjStarAlgEquiv (T i))) := by
      rwa [isCommutingContraction_congr e T, isBrehmerPositive_congr e T]
    unfold tailDefect; split_ifs; exact (map_zero e.conjStarAlgEquiv).symm

/-- One-step recursion between consecutive tail defect operators. -/
theorem tailDefect_eq_sub_tailDefect_succ {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (n : ℕ) :
    tailDefect T n = tailDefect T (n + 1) - T n ∘L tailDefect T (n + 1) ∘L (T n)† := by
  refine (eq_tailDefect_of_tendsto hT hB n fun x ↦ ?_).symm
  have hev : ∀ᶠ m in atTop, brehmerDefect T (Finset.Ico n m) x =
      brehmerDefect T (Finset.Ico (n + 1) m) x -
        T n (brehmerDefect T (Finset.Ico (n + 1) m) (((T n)†) x)) := by
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with m hm
    have hins : Finset.Ico n m = insert n (Finset.Ico (n + 1) m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hins, brehmerDefect_insert (isCommutingContraction_iff.mp hT).2 (by simp)]
    simp only [sub_apply, comp_apply]
  have h2 : Tendsto (fun m ↦ T n (brehmerDefect T (Finset.Ico (n + 1) m) (((T n)†) x)))
      atTop (𝓝 (T n (tailDefect T (n + 1) (((T n)†) x)))) :=
    ((T n).continuous.tendsto _).comp
      (tendsto_brehmerDefect_Ico_tailDefect hT hB (n + 1) (((T n)†) x))
  exact ((tendsto_brehmerDefect_Ico_tailDefect hT hB (n + 1) x).sub h2).congr'
    (hev.mono fun _ hm ↦ hm.symm)

private noncomputable def brehmerPowAction (T : ℕ → H →L[𝕜] H) (r : ℕ) (F : Finset ℕ)
    (X : H →L[𝕜] H) : H →L[𝕜] H :=
  ∑ G ∈ F.powerset, ((-1 : 𝕜) ^ G.card) • ((subsetOp T G ^ r) * X * (subsetOp T G ^ r)†)

private lemma brehmerPowAction_empty (T : ℕ → H →L[𝕜] H) (r : ℕ) (X : H →L[𝕜] H) :
    brehmerPowAction T r ∅ X = X := by
  simp [brehmerPowAction, show (1 : H →L[𝕜] H)† = 1 from star_one _]

private lemma brehmerPowAction_insert {T : ℕ → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (r : ℕ) {F : Finset ℕ} {j : ℕ} (hj : j ∉ F)
    (X : H →L[𝕜] H) :
    brehmerPowAction T r (insert j F) X =
      brehmerPowAction T r F X - (T j ^ r) * brehmerPowAction T r F X * (T j ^ r)† := by
  have hinj : Set.InjOn (insert j) (F.powerset : Set (Finset ℕ)) := fun G₁ hG₁ G₂ hG₂ h ↦ by
    simpa [Finset.erase_insert (fun h' ↦ hj (Finset.mem_powerset.mp hG₁ h')),
      Finset.erase_insert (fun h' ↦ hj (Finset.mem_powerset.mp hG₂ h'))] using
      congrArg (fun s : Finset ℕ ↦ s.erase j) h
  have hdisj : Disjoint F.powerset (F.powerset.image (insert j)) :=
    Finset.disjoint_left.mpr fun _ hG himg ↦ by
      rcases Finset.mem_image.mp himg with ⟨_, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hG (Finset.mem_insert_self j _))
  rw [brehmerPowAction, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← brehmerPowAction, sub_eq_add_neg]; congr 1
  rw [brehmerPowAction, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  have hjG : j ∉ G := fun h ↦ hj (Finset.mem_powerset.mp hG h)
  rw [Finset.card_insert_of_notMem hjG, pow_succ, mul_neg_one, neg_smul,
    subsetOp_insert_pow hcomm hjG r, mul_smul_comm, smul_mul_assoc]
  rw [← ContinuousLinearMap.mul_def, ← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint]
  simp only [mul_assoc]

private lemma brehmerPowAction_conj_step {T : ℕ → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (r : ℕ) (F : Finset ℕ) (i : ℕ) (X : H →L[𝕜] H) :
    brehmerPowAction T r F (X - T i * X * (T i)†) =
      brehmerPowAction T r F X - T i * brehmerPowAction T r F X * (T i)† := by
  have hcs : ∀ G : Finset ℕ, (subsetOp T G ^ r) * T i = T i * (subsetOp T G ^ r) := fun G ↦
    (show Commute (subsetOp T G) (T i) by
      rw [subsetOp_def, ← monomialOp_single_one T i]; exact monomialOp_comm hcomm _ _).pow_left r
  have hca : ∀ G : Finset ℕ, (T i)† * (subsetOp T G ^ r)† = (subsetOp T G ^ r)† * (T i)† :=
    fun G ↦ by simpa only [star_mul, star_eq_adjoint] using congrArg star (hcs G)
  rw [brehmerPowAction, brehmerPowAction, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; congr 2
  calc (subsetOp T G ^ r) * (T i * X * (T i)†) * (subsetOp T G ^ r)†
      = ((subsetOp T G ^ r) * T i) * X * ((T i)† * (subsetOp T G ^ r)†) := by simp only [mul_assoc]
    _ = (T i * (subsetOp T G ^ r)) * X * ((subsetOp T G ^ r)† * (T i)†) := by rw [hcs G, hca G]
    _ = T i * ((subsetOp T G ^ r) * X * (subsetOp T G ^ r)†) * (T i)† := by simp only [mul_assoc]

/-- The `n`-step recursion linking `defectSq T` and `tailDefect T n`. -/
theorem defectSq_eq_sum_powerset_tailDefect {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (n : ℕ) :
    defectSq T = ∑ G ∈ (Finset.range n).powerset, ((-1 : 𝕜) ^ G.card) •
      (subsetOp T G ∘L tailDefect T n ∘L (subsetOp T G)†) := by
  have heq : ∀ k, defectSq T = brehmerPowAction T 1 (Finset.range k) (tailDefect T k) := fun k ↦ by
    induction k with
    | zero => rw [Finset.range_zero, brehmerPowAction_empty, tailDefect_zero]
    | succ k ih =>
      rw [ih, tailDefect_eq_sub_tailDefect_succ hT hB k]
      change brehmerPowAction T 1 (Finset.range k)
          (tailDefect T (k + 1) - T k * tailDefect T (k + 1) * (T k)†) = _
      rw [brehmerPowAction_conj_step (isCommutingContraction_iff.mp hT).2 1, Finset.range_add_one,
        brehmerPowAction_insert (isCommutingContraction_iff.mp hT).2 1 Finset.notMem_range_self]
      simp only [pow_one]
  simpa only [brehmerPowAction, pow_one, ContinuousLinearMap.mul_def, comp_assoc] using heq n

private noncomputable def boxFinset (n r : ℕ) : Finset (ℕ →₀ ℕ) :=
  match n with
  | 0 => {0}
  | n + 1 => ((Finset.range r) ×ˢ boxFinset n r).image fun p ↦ Finsupp.single n p.1 + p.2

private lemma mem_boxFinset_iff {n r : ℕ} {α : ℕ →₀ ℕ} :
    α ∈ boxFinset n r ↔ α.support ⊆ Finset.range n ∧ ∀ i < n, α i < r := by
  induction n generalizing α with
  | zero => simp [boxFinset]
  | succ n ih =>
    simp only [boxFinset, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨k, β, ⟨hk, hβ⟩, rfl⟩
      obtain ⟨hβs, hβl⟩ := ih.mp hβ
      refine ⟨fun i hi ↦ Finset.mem_range.mpr ?_, fun i hi ↦ ?_⟩
      · by_cases hin : i = n
        · omega
        · have hβi : i ∈ β.support := by
            rw [Finsupp.mem_support_iff] at hi ⊢; simpa [Finsupp.single_eq_of_ne hin] using hi
          exact Nat.lt_succ_of_lt (Finset.mem_range.mp (hβs hβi))
      · by_cases hin : i = n
        · subst hin
          have h0 : β i = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ Nat.lt_irrefl i (Finset.mem_range.mp (hβs h))
          simpa [h0] using hk
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hin, zero_add]; exact hβl i (by omega)
    · rintro ⟨hsupp, hlt⟩
      let β : ℕ →₀ ℕ := α - Finsupp.single n (α n)
      refine ⟨α n, β, ⟨hlt n (Nat.lt_succ_self n), ih.mpr ⟨fun i hi ↦ Finset.mem_range.mpr ?_,
        fun i hi ↦ ?_⟩⟩, ?_⟩
      · have hne : i ≠ n := by rintro rfl; simp [β] at hi
        have hαi : i ∈ α.support := by
          rw [Finsupp.mem_support_iff] at hi ⊢; simpa [β, Finsupp.single_eq_of_ne hne] using hi
        have := Finset.mem_range.mp (hsupp hαi); omega
      · have hne : i ≠ n := by omega
        simpa [β, Finsupp.single_eq_of_ne hne] using hlt i (Nat.lt_succ_of_lt hi)
      · ext i; by_cases hin : i = n <;> [subst hin; skip] <;> simp [β]

private lemma sum_boxFinset_eq_brehmerPowAction {T : ℕ → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (n r : ℕ) (X : H →L[𝕜] H) :
    ∑ α ∈ boxFinset n r,
        monomialOp T α * brehmerPowAction T 1 (Finset.range n) X * (monomialOp T α)† =
      brehmerPowAction T r (Finset.range n) X := by
  induction n generalizing X with
  | zero =>
    simp [boxFinset, brehmerPowAction_empty, show (1 : H →L[𝕜] H)† = 1 from star_one _]
  | succ n ih =>
    have hinj : Set.InjOn (fun p : ℕ × (ℕ →₀ ℕ) ↦ Finsupp.single n p.1 + p.2)
        (((Finset.range r) ×ˢ boxFinset n r : Finset _) : Set _) := by
      rintro ⟨k₁, β₁⟩ h₁ ⟨k₂, β₂⟩ h₂ h
      simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      have h1 : β₁ n = 0 := Finsupp.notMem_support_iff.mp fun hm ↦
        Nat.lt_irrefl n (Finset.mem_range.mp ((mem_boxFinset_iff.mp h₁.2).1 hm))
      have h2 : β₂ n = 0 := Finsupp.notMem_support_iff.mp fun hm ↦
        Nat.lt_irrefl n (Finset.mem_range.mp ((mem_boxFinset_iff.mp h₂.2).1 hm))
      have hk : k₁ = k₂ := by simpa [h1, h2] using congrArg (fun γ : ℕ →₀ ℕ ↦ γ n) h
      subst hk; exact Prod.ext rfl (add_left_cancel h)
    have hsplit : brehmerPowAction T 1 (Finset.range (n + 1)) X =
        brehmerPowAction T 1 (Finset.range n) (X - T n * X * (T n)†) := by
      rw [Finset.range_add_one, brehmerPowAction_insert hcomm 1 Finset.notMem_range_self,
        brehmerPowAction_conj_step hcomm 1]; simp only [pow_one]
    rw [hsplit]
    change ∑ α ∈ ((Finset.range r) ×ˢ boxFinset n r).image
        (fun p ↦ Finsupp.single n p.1 + p.2), _ = _
    rw [Finset.sum_image hinj, Finset.sum_product]
    set Y : H →L[𝕜] H := brehmerPowAction T r (Finset.range n) X
    have hinner : ∀ k ∈ Finset.range r,
        ∑ β ∈ boxFinset n r, monomialOp T (Finsupp.single n k + β) *
            brehmerPowAction T 1 (Finset.range n) (X - T n * X * (T n)†) *
            (monomialOp T (Finsupp.single n k + β))† =
        (T n ^ k) * Y * (T n ^ k)† - (T n ^ (k + 1)) * Y * (T n ^ (k + 1))† := fun k _ ↦ by
      have hfactor : ∑ β ∈ boxFinset n r, monomialOp T (Finsupp.single n k + β) *
            brehmerPowAction T 1 (Finset.range n) (X - T n * X * (T n)†) *
            (monomialOp T (Finsupp.single n k + β))† =
          (T n ^ k) * (∑ β ∈ boxFinset n r, monomialOp T β *
            brehmerPowAction T 1 (Finset.range n) (X - T n * X * (T n)†) * (monomialOp T β)†) *
            (T n ^ k)† := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [monomialOp_add hcomm, monomialOp_single, ← ContinuousLinearMap.mul_def,
          show (T n ^ k * monomialOp T β)† = (monomialOp T β)† * (T n ^ k)† from star_mul _ _]
        simp only [mul_assoc]
      rw [hfactor, ih (X - T n * X * (T n)†), brehmerPowAction_conj_step hcomm r,
        pow_succ (T n) k,
        show (T n ^ k * T n)† = (T n)† * (T n ^ k)† from star_mul _ _,
        mul_sub, sub_mul]; simp only [mul_assoc, Y]
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_range_sub' (fun k ↦ (T n ^ k) * Y * (T n ^ k)†) r,
      Finset.range_add_one, brehmerPowAction_insert hcomm r Finset.notMem_range_self]
    simp [Y, show (1 : H →L[𝕜] H)† = 1 from star_one _]

private lemma tendsto_boxFinset_tailDefect {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (hpure : IsPure T)
    (n : ℕ) (y : H) :
    Tendsto (fun r ↦ (∑ α ∈ boxFinset n r,
        monomialOp T α ∘L defectSq T ∘L (monomialOp T α)†) y)
      atTop (𝓝 (tailDefect T n y)) := by
  have hcomm := (isCommutingContraction_iff.mp hT).2
  have heq_r : ∀ r, ∑ α ∈ boxFinset n r, monomialOp T α ∘L defectSq T ∘L (monomialOp T α)† =
      brehmerPowAction T r (Finset.range n) (tailDefect T n) := fun r ↦ by
    have hd : defectSq T = brehmerPowAction T 1 (Finset.range n) (tailDefect T n) := by
      simpa only [brehmerPowAction, pow_one, ContinuousLinearMap.mul_def, comp_assoc] using
        defectSq_eq_sum_powerset_tailDefect hT hB n
    simpa only [ContinuousLinearMap.mul_def, comp_assoc] using
      (hd ▸ sum_boxFinset_eq_brehmerPowAction hcomm n r (tailDefect T n))
  simp_rw [heq_r]
  have hsplit : ∀ r, brehmerPowAction T r (Finset.range n) (tailDefect T n) y =
      tailDefect T n y + ∑ G ∈ (Finset.range n).powerset.erase ∅, ((-1 : 𝕜) ^ G.card) •
        ((subsetOp T G ^ r) * tailDefect T n * (subsetOp T G ^ r)†) y := fun r ↦ by
    rw [brehmerPowAction, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), add_apply,
      sum_apply]; congr 1
    simp [show (1 : H →L[𝕜] H)† = 1 from star_one _]
  simp_rw [hsplit]
  have hterm_zero : ∀ G ∈ (Finset.range n).powerset.erase ∅, Tendsto (fun r : ℕ ↦
      ((-1 : 𝕜) ^ G.card) • ((subsetOp T G ^ r) * tailDefect T n * (subsetOp T G ^ r)†) y)
      atTop (𝓝 0) := fun G hG ↦ by
    obtain ⟨i, hiG⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hG)
    suffices Tendsto (fun r : ℕ ↦ ((subsetOp T G ^ r) * tailDefect T n * (subsetOp T G ^ r)†) y)
        atTop (𝓝 0) by simpa only [smul_zero] using this.const_smul ((-1 : 𝕜) ^ G.card)
    refine squeeze_zero_norm (a := fun r : ℕ ↦ ‖((T i)† ^ r) y‖) (fun r ↦ ?_)
      (by simpa only [norm_zero] using (isPure_iff.mp hpure i y).norm)
    have hins : subsetOp T G = T i * subsetOp T (G.erase i) := by
      conv_lhs => rw [← Finset.insert_erase hiG]
      exact subsetOp_insert hcomm (Finset.notMem_erase i G)
    have hci : Commute (T i) (subsetOp T (G.erase i)) := by
      rw [subsetOp_def, ← monomialOp_single_one T i]; exact monomialOp_comm hcomm _ _
    have hpow : subsetOp T G ^ r = (subsetOp T (G.erase i) ^ r) * (T i ^ r) := by
      rw [hins, hci.eq, hci.symm.mul_pow r]
    have hsub_le : ‖subsetOp T G‖ ≤ 1 := by rw [subsetOp_def]; exact norm_monomialOp_le_one hT _
    have her_le : ‖subsetOp T (G.erase i)‖ ≤ 1 := by
      rw [subsetOp_def]; exact norm_monomialOp_le_one hT _
    have htd_le : ‖tailDefect T n‖ ≤ 1 :=
      opNorm_le_one_of_nonneg_le_one (tailDefect_nonneg T n) (tailDefect_le_one T n)
    have hstep1 : ‖((subsetOp T G ^ r) * tailDefect T n * (subsetOp T G ^ r)†) y‖ ≤
        ‖((subsetOp T G ^ r)†) y‖ :=
      calc ‖(subsetOp T G ^ r) (tailDefect T n (((subsetOp T G ^ r)†) y))‖
          ≤ ‖tailDefect T n (((subsetOp T G ^ r)†) y)‖ := by
            simpa only [one_mul] using
              (subsetOp T G ^ r).le_of_opNorm_le (norm_pow_le_one' hsub_le r) _
        _ ≤ ‖((subsetOp T G ^ r)†) y‖ := by
            simpa only [one_mul] using (tailDefect T n).le_of_opNorm_le htd_le _
    refine hstep1.trans ?_
    have hadj_comm : ((T i)† ^ r) * ((subsetOp T (G.erase i))† ^ r) =
        ((subsetOp T (G.erase i))† ^ r) * ((T i)† ^ r) := by
      have hc : Commute ((T i)†) ((subsetOp T (G.erase i))†) := by
        change (T i)† * (subsetOp T (G.erase i))† = (subsetOp T (G.erase i))† * (T i)†
        simpa only [star_mul, star_eq_adjoint] using congrArg star hci.eq.symm
      exact hc.pow_pow r r
    have hadj_fact : (subsetOp T G ^ r)† = ((subsetOp T (G.erase i))† ^ r) * ((T i)† ^ r) := by
      rw [hpow, ← star_eq_adjoint, star_mul, star_pow, star_pow, star_eq_adjoint, star_eq_adjoint,
        hadj_comm]
    rw [hadj_fact, ContinuousLinearMap.mul_def, comp_apply]
    simpa only [one_mul] using ((subsetOp T (G.erase i))† ^ r).le_of_opNorm_le
      (norm_pow_le_one' (by simpa only [ContinuousLinearMap.adjoint.norm_map] using her_le) r) _
  have htail_zero : Tendsto (fun r : ℕ ↦ ∑ G ∈ (Finset.range n).powerset.erase ∅,
      ((-1 : 𝕜) ^ G.card) • ((subsetOp T G ^ r) * tailDefect T n * (subsetOp T G ^ r)†) y)
      atTop (𝓝 0) := by
    have hind : ∀ s : Finset (Finset ℕ), s ⊆ (Finset.range n).powerset.erase ∅ →
        Tendsto (fun r : ℕ ↦ ∑ G ∈ s, ((-1 : 𝕜) ^ G.card) •
          ((subsetOp T G ^ r) * tailDefect T n * (subsetOp T G ^ r)†) y) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert G s hGs ih =>
        intro hsub; simp_rw [Finset.sum_insert hGs]
        simpa only [add_zero] using (hterm_zero G (hsub (Finset.mem_insert_self G s))).add
          (ih ((Finset.subset_insert G s).trans hsub))
    exact hind _ Finset.Subset.rfl
  simpa only [add_zero] using tendsto_const_nhds.add htail_zero

/-- For a pure commuting Brehmer-positive sequence `T : ℕ → H →L[𝕜] H` and `n : ℕ`, `tailDefect T n`
admits the unconditional SOT series expansion over multi-indices supported in `Finset.range n`. -/
theorem hasSum_tailDefect_apply {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (hpure : IsPure T)
    (n : ℕ) (x : H) :
    HasSum
      (fun α : {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n} ↦
        (monomialOp T α.1 ∘L defectSq T ∘L (monomialOp T α.1)†) x)
      (tailDefect T n x) := by
  let A : {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n} → H →L[𝕜] H :=
    fun α ↦ monomialOp T α.1 ∘L defectSq T ∘L (monomialOp T α.1)†
  have hApos : ∀ α, 0 ≤ A α := fun α ↦
    nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp (defectSq_nonneg T)).conj_adjoint _)
  let boxSub (r : ℕ) : Finset {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n} :=
    (boxFinset n r).attach.map
      ⟨fun p ↦ ⟨p.1, (mem_boxFinset_iff.mp p.2).1⟩,
       fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hboxSub_sum : ∀ r, ∑ α ∈ boxSub r, A α =
      ∑ α ∈ boxFinset n r, monomialOp T α ∘L defectSq T ∘L (monomialOp T α)† := fun r ↦ by
    rw [Finset.sum_map]
    exact Finset.sum_attach (boxFinset n r)
      (fun α ↦ monomialOp T α ∘L defectSq T ∘L (monomialOp T α)†)
  have hboxSub_mono : Monotone (fun r ↦ ∑ α ∈ boxSub r, A α) := fun r₁ r₂ hr ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun α hα ↦ by
      rcases Finset.mem_map.mp hα with ⟨⟨β, hβ⟩, _, rfl⟩
      exact Finset.mem_map.mpr ⟨⟨β, mem_boxFinset_iff.mpr
        ⟨(mem_boxFinset_iff.mp hβ).1, fun i hi ↦ (mem_boxFinset_iff.mp hβ).2 i hi |>.trans_le hr⟩⟩,
        Finset.mem_attach _ _, rfl⟩) fun α _ _ ↦ hApos α
  have hboxSub_le : ∀ r, ∑ α ∈ boxSub r, A α ≤ tailDefect T n := fun r ↦
    le_of_tendsto_pointwise (Filter.eventually_ge_atTop r |>.mono fun _ hrm ↦ hboxSub_mono hrm)
      (fun _ ↦ tendsto_const_nhds)
      (fun y ↦ by simpa only [hboxSub_sum] using tendsto_boxFinset_tailDefect hT hB hpure n y)
  have hcof : Tendsto boxSub atTop atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup (fun α ↦ (Finset.range n).sup α.1) + 1, fun r hr α hα ↦
      Finset.mem_map.mpr ⟨⟨α.1, mem_boxFinset_iff.mpr ⟨α.2, fun i hi ↦ by
        have h1 := Finset.le_sup (f := α.1) (Finset.mem_range.mpr hi)
        have h2 := Finset.le_sup (f := fun β : {β : ℕ →₀ ℕ // β.support ⊆ Finset.range n} ↦
          (Finset.range n).sup β.1) hα
        omega⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  have hbdd : ∀ s : Finset {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n},
      ∑ α ∈ s, A α ≤ tailDefect T n := fun s ↦ by
    obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (hcof.eventually (Filter.eventually_ge_atTop s))
    exact (Finset.sum_le_sum_of_subset_of_nonneg (hr r le_rfl) fun α _ _ ↦ hApos α).trans
      (hboxSub_le r)
  obtain ⟨S, -, -, hSsum⟩ :=
    exists_hasSum_of_nonneg_finset_sum_le (isSelfAdjoint_tailDefect T n) hApos hbdd
  have h1 : Tendsto (fun r ↦ ∑ α ∈ boxSub r, A α x) atTop (𝓝 (S x)) := (hSsum x).comp hcof
  have h2 : Tendsto (fun r ↦ ∑ α ∈ boxSub r, A α x) atTop (𝓝 (tailDefect T n x)) := by
    simpa only [← sum_apply, hboxSub_sum] using tendsto_boxFinset_tailDefect hT hB hpure n x
  have hSx : S x = tailDefect T n x := tendsto_nhds_unique h1 h2
  rw [← hSx]; exact hSsum x

private lemma sum_le_of_hasSum_nonneg {α : Type*} (A : α → H →L[𝕜] H) (S : H →L[𝕜] H)
    (hpos : ∀ a, 0 ≤ A a) (hsum : ∀ x, HasSum (fun a ↦ A a x) (S x)) (s : Finset α) :
    ∑ a ∈ s, A a ≤ S := by
  classical
  exact le_of_tendsto_pointwise
    (Filter.eventually_ge_atTop s |>.mono fun _ ht ↦
      Finset.sum_le_sum_of_subset_of_nonneg ht fun a _ _ ↦ hpos a)
    (fun _ ↦ tendsto_const_nhds) (fun x ↦ by
      have hs := hsum x; rw [HasSum, SummationFilter.unconditional_filter] at hs
      exact hs.congr fun t ↦ (sum_apply t A x).symm)

private lemma le_of_hasSum_le {α : Type*} (A : α → H →L[𝕜] H) (S B : H →L[𝕜] H)
    (hsum : ∀ x, HasSum (fun a ↦ A a x) (S x)) (hle : ∀ s : Finset α, ∑ a ∈ s, A a ≤ B) :
    S ≤ B := by
  classical
  exact le_of_tendsto_pointwise (A := fun s : Finset α ↦ ∑ a ∈ s, A a)
    (Filter.Eventually.of_forall hle) (fun x ↦ by
      have hs := hsum x; rw [HasSum, SummationFilter.unconditional_filter] at hs
      exact hs.congr fun t ↦ (sum_apply t A x).symm)
    (fun _ ↦ tendsto_const_nhds)

/-- For a pure commuting Brehmer-positive sequence `T : ℕ → H →L[𝕜] H`, `tailDefect T n` converges
strongly to `0 ≤ L ≤ 1`, which equals the unconditional strong sum of `T^α D_{T*}^2 (T*)^α` and
satisfies `HasSum (fun α ↦ ‖defectOp T (((monomialOp T α)†) x)‖²) (re ⟪L x, x⟫)`. -/
theorem exists_sotLimit_tailDefect_and_hasSum {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (hpure : IsPure T) :
    ∃ L : H →L[𝕜] H, 0 ≤ L ∧ L ≤ 1 ∧
      (∀ x, Tendsto (fun n ↦ tailDefect T n x) atTop (𝓝 (L x))) ∧
      (∀ x, HasSum (fun α : ℕ →₀ ℕ ↦
        (monomialOp T α ∘L defectSq T ∘L (monomialOp T α)†) x) (L x)) ∧
      (∀ x, HasSum (fun α : ℕ →₀ ℕ ↦ ‖defectOp T (((monomialOp T α)†) x)‖ ^ 2)
        (RCLike.re ⟪L x, x⟫_𝕜)) := by
  obtain ⟨L, hLsa, hLlim, htn_le_L, hL_le_one⟩ := exists_sotLimit_of_monotone_bddAbove
    (IsSelfAdjoint.one (R := H →L[𝕜] H)) (tailDefect_monotone hT hB) (tailDefect_le_one T)
  have h0_le_L : 0 ≤ L := (tailDefect_nonneg T 0).trans (htn_le_L 0)
  let A : (ℕ →₀ ℕ) → H →L[𝕜] H := fun α ↦ monomialOp T α ∘L defectSq T ∘L (monomialOp T α)†
  have hApos : ∀ α, 0 ≤ A α := fun α ↦
    nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp (defectSq_nonneg T)).conj_adjoint _)
  have hbdd : ∀ s : Finset (ℕ →₀ ℕ), ∑ α ∈ s, A α ≤ L := fun s ↦ by
    let n : ℕ := (s.biUnion Finsupp.support).sup id + 1
    let u : Finset {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n} :=
      s.attach.map ⟨fun p ↦ ⟨p.1, fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨p.1, p.2, hi⟩)))⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hu : ∑ α ∈ u, A α.1 = ∑ α ∈ s, A α := by rw [Finset.sum_map]; exact Finset.sum_attach s A
    rw [← hu]
    exact (sum_le_of_hasSum_nonneg
      (fun α : {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n} ↦ A α.1) (tailDefect T n)
      (fun α ↦ hApos α.1) (hasSum_tailDefect_apply hT hB hpure n) u).trans (htn_le_L n)
  obtain ⟨S, -, hSL, hSsum⟩ := exists_hasSum_of_nonneg_finset_sum_le hLsa hApos hbdd
  have htn_le_S : ∀ n, tailDefect T n ≤ S := fun n ↦
    le_of_hasSum_le (fun α : {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n} ↦ A α.1)
      (tailDefect T n) S (hasSum_tailDefect_apply hT hB hpure n) fun u ↦ by
      let emb : {α : ℕ →₀ ℕ // α.support ⊆ Finset.range n} ↪ (ℕ →₀ ℕ) :=
        ⟨Subtype.val, Subtype.val_injective⟩
      rw [show ∑ α ∈ u, A α.1 = ∑ α ∈ u.map emb, A α from (Finset.sum_map u emb A).symm]
      exact sum_le_of_hasSum_nonneg A S hApos hSsum (u.map emb)
  have hSeqL : S = L := le_antisymm hSL (le_of_tendsto_pointwise
    (Filter.Eventually.of_forall htn_le_S) hLlim (fun _ ↦ tendsto_const_nhds))
  subst hSeqL
  refine ⟨S, h0_le_L, hL_le_one, hLlim, hSsum, fun x ↦ ?_⟩
  have hcont : Continuous (fun y : H ↦ RCLike.re ⟪y, x⟫_𝕜) :=
    RCLike.reCLM.continuous.comp (continuous_id.inner continuous_const)
  have hsum_re : HasSum (fun α : ℕ →₀ ℕ ↦ RCLike.re ⟪A α x, x⟫_𝕜) (RCLike.re ⟪S x, x⟫_𝕜) :=
    ((hcont.tendsto (S x)).comp (hSsum x)).congr fun s ↦ by
      simp only [Function.comp_def, sum_inner, map_sum]
  refine hsum_re.congr_fun fun α ↦ ?_
  symm; change RCLike.re ⟪(monomialOp T α ∘L defectSq T ∘L (monomialOp T α)†) x, x⟫_𝕜 = _
  rw [comp_apply, comp_apply, ← adjoint_inner_right (monomialOp T α), norm_defectOp_apply_sq]

/-- For a pure commuting Brehmer-positive sequence `T : ℕ → H →L[𝕜] H`, `tailDefect T n` converges
strongly to `1` if and only if `∑' α, ‖defectOp T (((monomialOp T α)†) x)‖² = ‖x‖²` for all `x`. -/
theorem tendsto_tailDefect_one_iff_hasSum_norm_sq {T : ℕ → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) (hpure : IsPure T) :
    (∀ x, Tendsto (fun n ↦ tailDefect T n x) atTop (𝓝 x)) ↔
      ∀ x, HasSum (fun α : ℕ →₀ ℕ ↦ ‖defectOp T (((monomialOp T α)†) x)‖ ^ 2) (‖x‖ ^ 2) := by
  obtain ⟨L, _, hL1, hLlim, -, hLnorm⟩ := exists_sotLimit_tailDefect_and_hasSum hT hB hpure
  refine ⟨fun h1 x ↦ by
      simpa only [tendsto_nhds_unique (hLlim x) (h1 x),
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] using hLnorm x,
    fun hsum x ↦ ?_⟩
  have hre : ∀ y : H, RCLike.re ⟪((1 : H →L[𝕜] H) - L) y, y⟫_𝕜 = 0 := fun y ↦ by
    have heq : RCLike.re ⟪L y, y⟫_𝕜 = ‖y‖ ^ 2 := (hLnorm y).unique (hsum y)
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), heq, sub_self]
  have hsq : ‖((1 : H →L[𝕜] H) - L) x‖ ^ 2 ≤ 1 * RCLike.re ⟪((1 : H →L[𝕜] H) - L) x, x⟫_𝕜 :=
    (le_def.mp hL1).norm_apply_sq_le_mul_re_inner (fun y ↦ by rw [hre y]; positivity) x
  rw [hre x, mul_zero] at hsq
  have hLx : L x = x :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).symm
  simpa only [hLx] using hLlim x

end TailDefect

section BeurlingDecomposition

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma monomialOp_restrict {ι : Type*} {V : ι → H →L[𝕜] H}
    (hcomm : ∀ i j, V i ∘L V j = V j ∘L V i) {K : Submodule 𝕜 H}
    (hinv : ∀ i, ∀ x ∈ K, V i x ∈ K) (α : ι →₀ ℕ) (x : K) :
    (monomialOp (fun i ↦ (V i).restrict (hinv i)) α x : H) = monomialOp V α x := by
  classical
  have hcommK : ∀ i j, (V i).restrict (hinv i) ∘L (V j).restrict (hinv j) =
      (V j).restrict (hinv j) ∘L (V i).restrict (hinv i) := fun i j ↦ by
    ext y; exact congr($(hcomm i j) (y : H))
  have hpow : ∀ (i : ι) (n : ℕ) (y : K), ((((V i).restrict (hinv i)) ^ n) y : H) = (V i ^ n) y :=
    fun i n ↦ by
      induction n with
      | zero => intro y; simp
      | succ k ih => intro y; rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply,
          coe_restrict_apply, ih, pow_succ', ContinuousLinearMap.mul_def, comp_apply]
  induction α using Finsupp.induction generalizing x with
  | zero => simp
  | single_add i n α _ _ ih =>
    rw [monomialOp_add hcommK, monomialOp_add hcomm, monomialOp_single, monomialOp_single,
      comp_apply, comp_apply, hpow, ih]

private lemma starProjection_congr {K₁ K₂ : Submodule 𝕜 H} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection :=
  ContinuousLinearMap.ext fun x ↦
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (h ▸ K₁.starProjection_apply_mem x) fun y hy ↦
        (Submodule.mem_orthogonal' K₁ _).mp
          (K₁.sub_starProjection_mem_orthogonal x) y (h ▸ hy)).symm

variable [CompleteSpace H]

private lemma isStarProjection_one_sub_self_adjoint_of_isometry {V : H →L[𝕜] H}
    (hV : Isometry V) : IsStarProjection (1 - V ∘L V†) := by
  have hVV : V† ∘L V = 1 := (isometry_iff_adjoint_comp_self V).mp hV
  refine IsStarProjection.one_sub ⟨?_, (isPositive_self_comp_adjoint V).isSelfAdjoint⟩
  change (V ∘L V†) ∘L (V ∘L V†) = V ∘L V†
  calc (V ∘L V†) ∘L (V ∘L V†) = V ∘L (V† ∘L V) ∘L V† := by simp only [comp_assoc]
    _ = V ∘L V† := by rw [hVV, one_comp_eq]

private lemma isStarProjection_brehmerDefect_of_isDoublyCommuting_isometry {ι : Type*}
    {V : ι → H →L[𝕜] H} (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V)
    (F : Finset ι) : IsStarProjection (brehmerDefect V F) := by
  classical
  induction F using Finset.induction with
  | empty => rw [brehmerDefect_empty]; exact IsStarProjection.one (H →L[𝕜] H)
  | insert j F hj ih =>
    rw [brehmerDefect_insert_of_isDoublyCommuting hdc hj]
    have hQj := isStarProjection_one_sub_self_adjoint_of_isometry (hiso j)
    have hprod_sa : IsSelfAdjoint ((1 - V j ∘L (V j)†) ∘L brehmerDefect V F) := by
      rw [← brehmerDefect_insert_of_isDoublyCommuting hdc hj]
      exact isSelfAdjoint_brehmerDefect V (insert j F)
    have hcomm : (1 - V j ∘L (V j)†) ∘L brehmerDefect V F =
        brehmerDefect V F ∘L (1 - V j ∘L (V j)†) := by
      have h := hprod_sa.adjoint_eq
      rw [adjoint_comp, hQj.isSelfAdjoint.adjoint_eq, ih.isSelfAdjoint.adjoint_eq] at h
      exact h.symm
    have hQid : (1 - V j ∘L (V j)†) ∘L (1 - V j ∘L (V j)†) = 1 - V j ∘L (V j)† := hQj.1.eq
    have hFid : brehmerDefect V F ∘L brehmerDefect V F = brehmerDefect V F := ih.1.eq
    refine ⟨?_, hprod_sa⟩
    change ((1 - V j ∘L (V j)†) ∘L brehmerDefect V F) ∘L
        ((1 - V j ∘L (V j)†) ∘L brehmerDefect V F) = (1 - V j ∘L (V j)†) ∘L brehmerDefect V F
    calc ((1 - V j ∘L (V j)†) ∘L brehmerDefect V F) ∘L ((1 - V j ∘L (V j)†) ∘L brehmerDefect V F)
        = (1 - V j ∘L (V j)†) ∘L (brehmerDefect V F ∘L (1 - V j ∘L (V j)†)) ∘L
          brehmerDefect V F := by simp only [comp_assoc]
      _ = ((1 - V j ∘L (V j)†) ∘L (1 - V j ∘L (V j)†)) ∘L
          (brehmerDefect V F ∘L brehmerDefect V F) := by rw [← hcomm]; simp only [comp_assoc]
      _ = (1 - V j ∘L (V j)†) ∘L brehmerDefect V F := by rw [hQid, hFid]

/-- For a doubly commuting family of isometries `V`, `defectSq V` is an orthogonal projection. -/
theorem isStarProjection_defectSq_of_isDoublyCommuting_isometry {ι : Type*}
    {V : ι → H →L[𝕜] H} (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    IsStarProjection (defectSq V) := by
  classical
  have hVc := isCommutingContraction_of_isometry_comm hiso (isDoublyCommuting_iff.mp hdc).1
  have hBV := IsBrehmerPositive.of_isDoublyCommuting (isCommutingContraction_iff.mp hVc).1 hdc
  refine ⟨?_, isSelfAdjoint_defectSq V⟩
  change defectSq V ∘L defectSq V = defectSq V
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hlim1 : Tendsto (fun F : Finset ι ↦ brehmerDefect V F (brehmerDefect V F x))
      atTop (𝓝 (defectSq V x)) :=
    (tendsto_brehmerDefect_defectSq hVc hBV x).congr fun F ↦
      (congr($((isStarProjection_brehmerDefect_of_isDoublyCommuting_isometry hiso hdc F).1.eq)
        x)).symm
  have hlim2 : Tendsto (fun F : Finset ι ↦ brehmerDefect V F (brehmerDefect V F x))
      atTop (𝓝 (defectSq V (defectSq V x))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp (tendsto_brehmerDefect_defectSq hVc hBV x)
      (ε / 2) (by positivity)
    obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_brehmerDefect_defectSq hVc hBV (defectSq V x)) (ε / 2) (by positivity)
    refine ⟨F₁ ∪ F₂, fun F hF ↦ ?_⟩
    have hnormF : ‖brehmerDefect V F‖ ≤ 1 := opNorm_le_one_of_nonneg_le_one
      (isBrehmerPositive_iff.mp hBV F) (hBV.le_one (isCommutingContraction_iff.mp hVc).2 F)
    rw [dist_eq_norm]
    calc ‖brehmerDefect V F (brehmerDefect V F x) - defectSq V (defectSq V x)‖
        = ‖brehmerDefect V F (brehmerDefect V F x - defectSq V x) +
            (brehmerDefect V F (defectSq V x) - defectSq V (defectSq V x))‖ := by
          rw [map_sub, sub_add_sub_cancel]
      _ ≤ ‖brehmerDefect V F (brehmerDefect V F x - defectSq V x)‖ +
            ‖brehmerDefect V F (defectSq V x) - defectSq V (defectSq V x)‖ := norm_add_le _ _
      _ ≤ ‖brehmerDefect V F x - defectSq V x‖ +
            ‖brehmerDefect V F (defectSq V x) - defectSq V (defectSq V x)‖ := by
          gcongr; simpa only [one_mul] using (brehmerDefect V F).le_of_opNorm_le hnormF _
      _ < ε / 2 + ε / 2 := add_lt_add
          (by simpa only [dist_eq_norm] using hF₁ F (Finset.subset_union_left.trans hF))
          (by simpa only [dist_eq_norm] using hF₂ F (Finset.subset_union_right.trans hF))
      _ = ε := add_halves ε
  exact tendsto_nhds_unique hlim2 hlim1

/-- For a doubly commuting family of isometries `V`, `defectOp V = defectSq V`. -/
theorem defectOp_eq_defectSq_of_isDoublyCommuting_isometry {ι : Type*}
    {V : ι → H →L[𝕜] H} (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    defectOp V = defectSq V :=
  posSqrt_of_isStarProjection (isStarProjection_defectSq_of_isDoublyCommuting_isometry hiso hdc)

/-- For a doubly commuting family of isometries `V`, the defect space equals `⨅ i, (V i)†.ker`. -/
theorem defectSpace_eq_iInf_ker_adjoint {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    defectSpace V = ⨅ i, (V i)†.ker := by
  classical
  have hVc := isCommutingContraction_of_isometry_comm hiso (isDoublyCommuting_iff.mp hdc).1
  have hBV := IsBrehmerPositive.of_isDoublyCommuting (isCommutingContraction_iff.mp hVc).1 hdc
  have hrange_eq : (defectSq V).range = ⨅ i, (V i)†.ker := by
    ext x; simp only [LinearMap.mem_range, coe_coe, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩ i
      have hQi : ∀ F : Finset ι, i ∈ F →
          (1 - V i ∘L (V i)†) (brehmerDefect V F z) = brehmerDefect V F z := fun F hiF ↦ by
        conv_lhs => rw [← Finset.insert_erase hiF,
          brehmerDefect_insert_of_isDoublyCommuting hdc (Finset.notMem_erase i F)]
        conv_rhs => rw [← Finset.insert_erase hiF,
          brehmerDefect_insert_of_isDoublyCommuting hdc (Finset.notMem_erase i F)]
        have hid : (1 - V i ∘L (V i)†) ∘L (1 - V i ∘L (V i)†) = 1 - V i ∘L (V i)† :=
          (isStarProjection_one_sub_self_adjoint_of_isometry (hiso i)).1.eq
        rw [← comp_apply, ← comp_assoc, hid]
      have hfix : (1 - V i ∘L (V i)†) (defectSq V z) = defectSq V z := tendsto_nhds_unique
        (((1 - V i ∘L (V i)†).continuous.tendsto _).comp (tendsto_brehmerDefect_defectSq hVc hBV z))
        ((tendsto_brehmerDefect_defectSq hVc hBV z).congr'
          ((Filter.eventually_ge_atTop ({i} : Finset ι)).mono fun F hF ↦
            (hQi F (hF (Finset.mem_singleton_self i))).symm))
      simp only [sub_apply, one_apply_eq_self, comp_apply, sub_eq_self] at hfix
      exact (hiso i).injective (hfix.trans (map_zero (V i)).symm)
    · intro hx
      refine ⟨x, tendsto_nhds_unique
        ((tendsto_brehmerDefect_defectSq hVc hBV x).congr fun F ↦ ?_) tendsto_const_nhds⟩
      induction F using Finset.induction with
      | empty => simp
      | insert j F hj ih =>
        rw [brehmerDefect_insert_of_isDoublyCommuting hdc hj, comp_apply, ih]; simp [hx j]
  have hclosed_ker : IsClosed ((⨅ i, (V i)†.ker : Submodule 𝕜 H) : Set H) := by
    rw [show ((⨅ i, (V i)†.ker : Submodule 𝕜 H) : Set H) = ⋂ i, ((V i)†.ker : Set H) by
      ext y; simp]
    exact isClosed_iInter fun i ↦ ((V i)†).isClosed_ker
  rw [defectSpace_def, defectOp_eq_defectSq_of_isDoublyCommuting_isometry hiso hdc, hrange_eq]
  exact hclosed_ker.submodule_topologicalClosure_eq

/-- For a doubly commuting family of isometries `V`, `defectSq V` is the orthogonal projection onto
`defectSpace V`. -/
theorem defectSq_eq_starProjection_defectSpace {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    defectSq V = (defectSpace V).starProjection := by
  have hproj := isStarProjection_defectSq_of_isDoublyCommuting_isometry hiso hdc
  have hcl : IsClosed ((defectSq V).range : Set H) := by
    have heq : ((defectSq V).range : Set H) = ((1 - defectSq V).ker : Set H) := by
      ext w
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, LinearMap.mem_ker, sub_apply,
        one_apply_eq_self, sub_eq_zero]
      exact ⟨by rintro ⟨u, rfl⟩; exact (congr($(hproj.1.eq) u)).symm, fun hw ↦ ⟨w, hw.symm⟩⟩
    rw [heq]; exact (1 - defectSq V).isClosed_ker
  have hrange : (defectSq V).range = defectSpace V := by
    rw [defectSpace_def, defectOp_eq_defectSq_of_isDoublyCommuting_isometry hiso hdc,
      hcl.submodule_topologicalClosure_eq]
  obtain ⟨_, hP⟩ := isStarProjection_iff_eq_starProjection_range.mp hproj
  exact hP.trans (starProjection_congr hrange)

/-- For a doubly commuting family of isometries `V`, `defectSq V` equals the orthogonal projection
onto `⨅ i, (V i)†.ker`. -/
theorem defectSq_eq_starProjection_of_isDoublyCommuting_isometry {ι : Type*}
    {V : ι → H →L[𝕜] H} (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V)
    [(⨅ i, (V i)†.ker).HasOrthogonalProjection] :
    defectSq V = (⨅ i, (V i)†.ker).starProjection :=
  (defectSq_eq_starProjection_defectSpace hiso hdc).trans
    (starProjection_congr (defectSpace_eq_iInf_ker_adjoint hiso hdc))

/-- The **Beurling subspace** `ℋ_B = closure (⨆ α, V^α (defectSpace V))` of `V : ι → H →L[𝕜] H`. -/
noncomputable def beurlingSubspace {ι : Type*} (V : ι → H →L[𝕜] H) : Submodule 𝕜 H :=
  (⨆ α : ι →₀ ℕ, (defectSpace V).map (monomialOp V α).toLinearMap).topologicalClosure

theorem beurlingSubspace_def {ι : Type*} (V : ι → H →L[𝕜] H) :
    beurlingSubspace V =
      (⨆ α : ι →₀ ℕ, (defectSpace V).map (monomialOp V α).toLinearMap).topologicalClosure := by
  rfl

/-- The Beurling subspace is closed in `H`. -/
theorem isClosed_beurlingSubspace {ι : Type*} (V : ι → H →L[𝕜] H) :
    IsClosed (beurlingSubspace V : Set H) := Submodule.isClosed_topologicalClosure _

instance completeSpace_beurlingSubspace {ι : Type*} (V : ι → H →L[𝕜] H) :
    CompleteSpace (beurlingSubspace V) := (isClosed_beurlingSubspace V).completeSpace_coe

/-- A family `V : ι → H →L[𝕜] H` is of **Beurling type** if the closed linear span of the iterates
`monomialOp V α (defectSpace V)` is the entire space `H`. -/
def IsBeurlingType {ι : Type*} (V : ι → H →L[𝕜] H) : Prop :=
  (⨆ α : ι →₀ ℕ, (defectSpace V).map (monomialOp V α).toLinearMap).topologicalClosure = ⊤

theorem isBeurlingType_iff {ι : Type*} {V : ι → H →L[𝕜] H} :
    IsBeurlingType V ↔
      (⨆ α : ι →₀ ℕ, (defectSpace V).map (monomialOp V α).toLinearMap).topologicalClosure = ⊤ :=
  Iff.rfl

theorem isBeurlingType_iff_beurlingSubspace_eq_top {ι : Type*} {V : ι → H →L[𝕜] H} :
    IsBeurlingType V ↔ beurlingSubspace V = ⊤ := by rfl

/-- Conjugation by a linear isometric equivalence maps `beurlingSubspace V` onto the Beurling
subspace of the conjugated family. -/
theorem beurlingSubspace_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} (V : ι → H →L[𝕜] H) :
    beurlingSubspace (fun i ↦ e.conjStarAlgEquiv (V i)) =
      (beurlingSubspace V).map e.toLinearMap := by
  have hterm : ∀ α : ι →₀ ℕ,
      (defectSpace (fun i ↦ e.conjStarAlgEquiv (V i))).map
        (monomialOp (fun i ↦ e.conjStarAlgEquiv (V i)) α).toLinearMap =
      ((defectSpace V).map (monomialOp V α).toLinearMap).map e.toLinearMap := fun α ↦ by
    rw [defectSpace_conj, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1; ext x; simp [monomialOp_conj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [beurlingSubspace_def, beurlingSubspace_def]
  simp_rw [hterm, ← Submodule.map_iSup]
  exact SetLike.coe_injective (e.toHomeomorph.image_closure _).symm

/-- Conjugation by a linear isometric equivalence preserves `IsBeurlingType`. -/
theorem IsBeurlingType.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} {V : ι → H →L[𝕜] H}
    (hV : IsBeurlingType V) : IsBeurlingType (fun i ↦ e.conjStarAlgEquiv (V i)) := by
  rw [isBeurlingType_iff_beurlingSubspace_eq_top, beurlingSubspace_conj,
    isBeurlingType_iff_beurlingSubspace_eq_top.mp hV]
  exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)

/-- `IsBeurlingType` is invariant under unitary equivalence. -/
theorem isBeurlingType_congr {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} (V : ι → H →L[𝕜] H) :
    IsBeurlingType (fun i ↦ e.conjStarAlgEquiv (V i)) ↔ IsBeurlingType V :=
  ⟨fun h ↦ by convert h.conj e.symm using 1; ext i x; simp, fun h ↦ h.conj e⟩

private lemma inner_monomialOp_defectSpace_eq_zero {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) {α β : ι →₀ ℕ} (hne : α ≠ β)
    {u v : H} (hu : u ∈ defectSpace V) (hv : v ∈ defectSpace V) :
    ⟪monomialOp V α u, monomialOp V β v⟫_𝕜 = 0 := by
  have hcomm := (isDoublyCommuting_iff.mp hdc).1
  have hstep : ∀ {α₁ β₁ : ι →₀ ℕ} {w₁ w₂ : H}, w₁ ∈ defectSpace V →
      (∃ i, α₁ i < β₁ i) → ⟪monomialOp V α₁ w₁, monomialOp V β₁ w₂⟫_𝕜 = 0 := by
    intro α₁ β₁ w₁ w₂ hw₁ ⟨i, hilt⟩
    set γ : ι →₀ ℕ := α₁ ⊓ β₁
    have hα₁ : α₁ = γ + (α₁ - γ) := by ext j; simp [γ]
    have hβ₁ : β₁ = γ + (β₁ - γ) := by ext j; simp [γ]
    have hVγ : (monomialOp V γ)† ∘L monomialOp V γ = 1 :=
      (isometry_iff_adjoint_comp_self _).mp (isometry_monomialOp hcomm hiso γ)
    have hdisj : (β₁ - γ) ⊓ (α₁ - γ) = 0 := by ext j; simp [γ]; omega
    have hβ_split : β₁ - γ = Finsupp.single i 1 + ((β₁ - γ) - Finsupp.single i 1) := by
      ext j; by_cases hji : j = i
      · subst hji; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.inf_apply,
          Finsupp.single_eq_same, γ]; omega
      · simp [Finsupp.single_eq_of_ne hji]
    have hker : ((V i)†) w₁ = 0 := by
      rw [defectSpace_eq_iInf_ker_adjoint hiso hdc] at hw₁; exact (Submodule.mem_iInf _).mp hw₁ i
    have hcancel : ((monomialOp V β₁)† ∘L monomialOp V α₁) w₁ = 0 :=
      calc ((monomialOp V β₁)† ∘L monomialOp V α₁) w₁
          = ((monomialOp V (β₁ - γ))† ∘L ((monomialOp V γ)† ∘L monomialOp V γ) ∘L
              monomialOp V (α₁ - γ)) w₁ := by
            conv_lhs => rw [hα₁, hβ₁]
            rw [monomialOp_add hcomm, monomialOp_add hcomm, adjoint_comp]; simp only [comp_assoc]
        _ = ((monomialOp V (β₁ - γ))† ∘L monomialOp V (α₁ - γ)) w₁ := by rw [hVγ, one_comp_eq]
        _ = (monomialOp V (α₁ - γ) ∘L (monomialOp V (β₁ - γ))†) w₁ := by
            rw [monomialOp_comm_adjoint_of_disjoint hdc hdisj]
        _ = monomialOp V (α₁ - γ) (((monomialOp V ((β₁ - γ) - Finsupp.single i 1))†)
              (((V i)†) w₁)) := by
            conv_lhs => rw [hβ_split]
            rw [monomialOp_add hcomm, monomialOp_single_one, adjoint_comp]; simp only [comp_apply]
        _ = 0 := by rw [hker, map_zero, map_zero]
    rw [← adjoint_inner_left (monomialOp V β₁), ← comp_apply, hcancel, inner_zero_left]
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact hstep hu ⟨i, hlt⟩
  · rw [inner_eq_zero_symm]; exact hstep hv ⟨i, hgt⟩

/-- For a doubly commuting family of isometries `V`, the subspaces `V^α (defectSpace V)`
(`α : ι →₀ ℕ`) form an orthogonal family. -/
theorem orthogonalFamily_monomialOp_defectSpace {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    OrthogonalFamily 𝕜 (fun α : ι →₀ ℕ ↦ (defectSpace V).map (monomialOp V α).toLinearMap)
      (fun _ ↦ Submodule.subtypeₗᵢ _) := fun _ _ hne x y ↦ by
  rcases x.2 with ⟨u, hu, hux⟩; rcases y.2 with ⟨v, hv, hvy⟩
  change ⟪(x : H), (y : H)⟫_𝕜 = 0; rw [← hux, ← hvy]
  exact inner_monomialOp_defectSpace_eq_zero hiso hdc hne hu hv

/-- For a doubly commuting family of isometries `V`, `beurlingSubspace V` reduces every `V i`. -/
theorem beurlingSubspace_isReducing {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) (i : ι) :
    (beurlingSubspace V).IsReducing (V i) := by
  have hcomm := (isDoublyCommuting_iff.mp hdc).1
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  have hcl_inv : ∀ {A : H →L[𝕜] H},
      (∀ α : ι →₀ ℕ, ∀ u ∈ defectSpace V, A (monomialOp V α u) ∈ beurlingSubspace V) →
      beurlingSubspace V ∈ Module.End.invtSubmodule (A : Module.End 𝕜 H) := fun {A} hA ↦ by
    rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap,
      beurlingSubspace_def]
    refine Submodule.topologicalClosure_minimal _
      (iSup_le fun α ↦ by rintro _ ⟨u, hu, rfl⟩; exact hA α u hu)
      ((isClosed_beurlingSubspace V).preimage A.continuous)
  refine ⟨hcl_inv fun α u hu ↦ ?_, hcl_inv fun α u hu ↦ ?_⟩
  · rw [← comp_apply, ← monomialOp_single_one V i, ← monomialOp_add hcomm, beurlingSubspace_def]
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem (Finsupp.single i 1 + α) ⟨u, hu, rfl⟩)
  · by_cases hαi : α i = 0
    · have hdisj : Finsupp.single i 1 ⊓ α = 0 := by
        ext j; by_cases hji : j = i
        · subst hji; simp [hαi]
        · simp [Finsupp.single_eq_of_ne hji]
      have hci : (V i)† ∘L monomialOp V α = monomialOp V α ∘L (V i)† := by
        simpa only [monomialOp_single_one] using monomialOp_comm_adjoint_of_disjoint hdc hdisj
      have hker : ((V i)†) u = 0 := by
        rw [defectSpace_eq_iInf_ker_adjoint hiso hdc] at hu; exact (Submodule.mem_iInf _).mp hu i
      rw [← comp_apply, hci, comp_apply, hker, map_zero]; exact Submodule.zero_mem _
    · have hαs : α = Finsupp.single i 1 + (α - Finsupp.single i 1) := by
        ext j; by_cases hji : j = i
        · subst hji; simp; omega
        · simp [Finsupp.single_eq_of_ne hji]
      have hVi : (V i)† ∘L V i = 1 := (isometry_iff_adjoint_comp_self (V i)).mp (hiso i)
      have heq : ((V i)†) (monomialOp V α u) = monomialOp V (α - Finsupp.single i 1) u := by
        conv_lhs => rw [hαs]
        rw [monomialOp_add hcomm, monomialOp_single_one, ← comp_apply, ← comp_assoc, hVi,
          one_comp_eq]
      rw [heq, beurlingSubspace_def]
      exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem (α - Finsupp.single i 1) ⟨u, hu, rfl⟩)

/-- **Beurling-type wandering decomposition for doubly commuting isometries.** For any doubly
commuting family of isometries `V : ι → H →L[𝕜] H`, `H_B := beurlingSubspace V` and `H_0 := H_Bᗮ`
are closed joint-reducing subspaces of `V`; `V|_{H_B}` is of Beurling type and `V|_{H_0}` has
trivial defect space `⊥`. -/
theorem beurling_decomposition {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    ∃ (hB_inv : ∀ i, ∀ x ∈ beurlingSubspace V, V i x ∈ beurlingSubspace V)
      (h0_inv : ∀ i, ∀ x ∈ (beurlingSubspace V)ᗮ, V i x ∈ (beurlingSubspace V)ᗮ),
      (∀ i, (beurlingSubspace V).IsReducing (V i)) ∧
      (∀ i, (beurlingSubspace V)ᗮ.IsReducing (V i)) ∧
      IsBeurlingType (fun i ↦ (V i).restrict (hB_inv i)) ∧
      defectSpace (fun i ↦ (V i).restrict (h0_inv i)) = ⊥ := by
  have hB_red := beurlingSubspace_isReducing hiso hdc
  have h0_red : ∀ i, (beurlingSubspace V)ᗮ.IsReducing (V i) := fun i ↦
    (Submodule.isReducing_orthogonal_iff (beurlingSubspace V) (V i)).mpr (hB_red i)
  have hB_inv : ∀ i, ∀ x ∈ beurlingSubspace V, V i x ∈ beurlingSubspace V := fun i _ hx ↦
    (hB_red i).mem_invtSubmodule hx
  have hB_adj : ∀ i, ∀ x ∈ beurlingSubspace V, ((V i)†) x ∈ beurlingSubspace V := fun i _ hx ↦
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hB_red i)).2 hx
  have h0_inv : ∀ i, ∀ x ∈ (beurlingSubspace V)ᗮ, V i x ∈ (beurlingSubspace V)ᗮ := fun i _ hx ↦
    (h0_red i).mem_invtSubmodule hx
  have h0_adj : ∀ i, ∀ x ∈ (beurlingSubspace V)ᗮ, ((V i)†) x ∈ (beurlingSubspace V)ᗮ :=
    fun i _ hx ↦ (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (h0_red i)).2 hx
  have hdef_restrict : ∀ (K : Submodule 𝕜 H) [CompleteSpace K]
      (hinv : ∀ i, ∀ x ∈ K, V i x ∈ K) (hadj : ∀ i, ∀ x ∈ K, ((V i)†) x ∈ K) (x : K),
      x ∈ defectSpace (fun i ↦ (V i).restrict (hinv i)) ↔ (x : H) ∈ defectSpace V := by
    intro K _ hinv hadj x
    have hisoK : ∀ i, Isometry ((V i).restrict (hinv i)) := fun i ↦
      AddMonoidHomClass.isometry_of_norm _ fun y ↦ by
        rw [← Submodule.norm_coe, coe_restrict_apply, (hiso i).norm_map_of_map_zero (map_zero _),
          Submodule.norm_coe]
    have hdcK : IsDoublyCommuting (fun i ↦ (V i).restrict (hinv i)) := isDoublyCommuting_iff.mpr
      ⟨fun i j ↦ by ext y; exact congr($((isDoublyCommuting_iff.mp hdc).1 i j) (y : H)),
       fun i j hij ↦ by
         ext y; simp only [comp_apply, ContinuousLinearMap.adjoint_restrict (hinv j) (hadj j),
           coe_restrict_apply]
         exact congr($((isDoublyCommuting_iff.mp hdc).2 i j hij) (y : H))⟩
    rw [defectSpace_eq_iInf_ker_adjoint hisoK hdcK, defectSpace_eq_iInf_ker_adjoint hiso hdc]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, coe_coe,
      ContinuousLinearMap.adjoint_restrict (hinv _) (hadj _)]
    exact ⟨fun hx i ↦ congrArg Subtype.val (hx i), fun hx i ↦ Subtype.ext (hx i)⟩
  have hdef_le_B : defectSpace V ≤ beurlingSubspace V := fun u hu ↦ by
    rw [beurlingSubspace_def]
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem 0 ⟨u, hu, by simp⟩)
  refine ⟨hB_inv, h0_inv, hB_red, h0_red, ?_, ?_⟩
  · rw [isBeurlingType_iff, eq_top_iff]
    set L : Submodule 𝕜 (beurlingSubspace V) :=
      (⨆ α : ι →₀ ℕ, (defectSpace (fun i ↦ (V i).restrict (hB_inv i))).map
        (monomialOp (fun i ↦ (V i).restrict (hB_inv i)) α).toLinearMap).topologicalClosure
    have hL_closed : IsClosed (L.map (beurlingSubspace V).subtype : Set H) :=
      (beurlingSubspace V).subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _
        (Submodule.isClosed_topologicalClosure _)
    have hB_le : beurlingSubspace V ≤ L.map (beurlingSubspace V).subtype := by
      conv_lhs => rw [beurlingSubspace_def]
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun α ↦ ?_) hL_closed
      rintro _ ⟨u, hu, rfl⟩
      let u' : beurlingSubspace V := ⟨u, hdef_le_B hu⟩
      exact ⟨monomialOp (fun i ↦ (V i).restrict (hB_inv i)) α u',
        Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem α
          ⟨u', (hdef_restrict _ hB_inv hB_adj u').mpr hu, rfl⟩),
        monomialOp_restrict (isDoublyCommuting_iff.mp hdc).1 hB_inv α u'⟩
    intro x _
    rcases hB_le x.2 with ⟨y, hyL, hyx⟩; rwa [← Subtype.ext hyx]
  · rw [eq_bot_iff]; intro x hx
    have hxB : (x : H) ∈ beurlingSubspace V := hdef_le_B ((hdef_restrict _ h0_inv h0_adj x).mp hx)
    exact Subtype.ext (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal' (beurlingSubspace V) x).mp x.2 x hxB))

end BeurlingDecomposition

section ComplexBeurlingModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def monomialDefectLinearIsometry {ι : Type*} (V : ι → H →L[ℂ] H)
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) (α : ι →₀ ℕ) :
    defectSpace V →ₗᵢ[ℂ] H where
  toLinearMap := (monomialOp V α).toLinearMap.comp (defectSpace V).subtype
  norm_map' u := by
    change ‖monomialOp V α (u : H)‖ = ‖u‖
    rw [(isometry_monomialOp (isDoublyCommuting_iff.mp hdc).1 hiso α).norm_map_of_map_zero
      (map_zero _), Submodule.norm_coe]

private lemma orthogonalFamily_monomialDefectLinearIsometry {ι : Type*} (V : ι → H →L[ℂ] H)
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    OrthogonalFamily ℂ (fun _ : ι →₀ ℕ ↦ defectSpace V)
      (monomialDefectLinearIsometry V hiso hdc) := fun _ _ hne u v ↦
  inner_monomialOp_defectSpace_eq_zero hiso hdc hne u.2 v.2

/-- The canonical **Beurling model isometry** `HardySpace ι (defectSpace V) →ₗᵢ[ℂ] H` for doubly
commuting isometries `V` on a complex Hilbert space `H`, mapping `monomialVec ι α u ↦ V^α u`. -/
noncomputable def beurlingModelIsometry {ι : Type*} (V : ι → H →L[ℂ] H)
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    HardyMultidisk.HardySpace ι (defectSpace V) →ₗᵢ[ℂ] H :=
  (orthogonalFamily_monomialDefectLinearIsometry V hiso hdc).linearIsometry

@[simp]
theorem beurlingModelIsometry_monomialVec {ι : Type*} (V : ι → H →L[ℂ] H)
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V)
    (α : ι →₀ ℕ) (u : defectSpace V) :
    beurlingModelIsometry V hiso hdc (HardyMultidisk.monomialVec ι α u) = monomialOp V α u := by
  classical
  rw [beurlingModelIsometry, HardyMultidisk.monomialVec_def,
    OrthogonalFamily.linearIsometry_apply_single]; rfl

theorem hasSum_beurlingModelIsometry {ι : Type*} (V : ι → H →L[ℂ] H)
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V)
    (f : HardyMultidisk.HardySpace ι (defectSpace V)) :
    HasSum (fun α : ι →₀ ℕ ↦ monomialOp V α (f α)) (beurlingModelIsometry V hiso hdc f) :=
  (orthogonalFamily_monomialDefectLinearIsometry V hiso hdc).hasSum_linearIsometry f

/-- The range of `beurlingModelIsometry V` is `beurlingSubspace V`. -/
theorem range_beurlingModelIsometry {ι : Type*} (V : ι → H →L[ℂ] H)
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    LinearMap.range (beurlingModelIsometry V hiso hdc).toLinearMap = beurlingSubspace V := by
  rw [beurlingModelIsometry, OrthogonalFamily.range_linearIsometry, beurlingSubspace_def]
  congr 1; refine iSup_congr fun α ↦ ?_; ext x; simp [monomialDefectLinearIsometry]

/-- `beurlingModelIsometry V` intertwines each coordinate shift with `V i`. -/
theorem beurlingModelIsometry_coordShift {ι : Type*} (V : ι → H →L[ℂ] H)
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) (i : ι) :
    (beurlingModelIsometry V hiso hdc).toContinuousLinearMap ∘L
        HardyMultidisk.coordShift ι (defectSpace V) i =
      V i ∘L (beurlingModelIsometry V hiso hdc).toContinuousLinearMap := by
  have hcomm := (isDoublyCommuting_iff.mp hdc).1
  set L₁ := (beurlingModelIsometry V hiso hdc).toContinuousLinearMap ∘L
    HardyMultidisk.coordShift ι (defectSpace V) i
  set L₂ := V i ∘L (beurlingModelIsometry V hiso hdc).toContinuousLinearMap
  have hle : Submodule.span ℂ {f : HardyMultidisk.HardySpace ι (defectSpace V) |
      ∃ α u, f = HardyMultidisk.monomialVec ι α u} ≤
      LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap :=
    Submodule.span_le.mpr fun _ ⟨α, u, hr⟩ ↦ by
      rw [hr]; change L₁ (HardyMultidisk.monomialVec ι α u) = L₂ (HardyMultidisk.monomialVec ι α u)
      simp only [L₁, L₂, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        HardyMultidisk.coordShift_monomialVec, beurlingModelIsometry_monomialVec]
      rw [add_comm, monomialOp_add hcomm, monomialOp_single_one, comp_apply]
  exact ContinuousLinearMap.ext fun f ↦
    closure_minimal (show _ ⊆ {g | L₁ g = L₂ g} from hle)
      (isClosed_eq L₁.continuous L₂.continuous) (HardyMultidisk.dense_span_monomialVec f)

private lemma monomialOp_coordShift {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (α : ι →₀ ℕ) :
    monomialOp (HardyMultidisk.coordShift ι E) α = HardyMultidisk.monomialShift ι E α := by
  classical
  induction α using Finsupp.induction with
  | zero => rw [monomialOp_zero, HardyMultidisk.monomialShift_zero]; rfl
  | single_add i n α _ _ ih =>
    rw [monomialOp_add HardyMultidisk.coordShift_comm, monomialOp_single, ih,
      HardyMultidisk.monomialShift_add, HardyMultidisk.monomialShift_single_pow]

/-- The defect space of `HardyMultidisk.coordShift ι E` is `range (constVecCLM ι E)`. -/
theorem defectSpace_coordShift {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    defectSpace (HardyMultidisk.coordShift ι E) =
      LinearMap.range (HardyMultidisk.constVecCLM ι E).toLinearMap := by
  have hiso : ∀ i : ι, Isometry (HardyMultidisk.coordShift ι E i) :=
    fun i ↦ HardyMultidisk.isometry_coordShift i
  have hdc : IsDoublyCommuting (HardyMultidisk.coordShift ι E) := isDoublyCommuting_iff.mpr
    ⟨HardyMultidisk.coordShift_comm, fun _ _ hij ↦ HardyMultidisk.coordShift_doublyCommuting hij⟩
  rw [defectSpace_eq_iInf_ker_adjoint (H := HardyMultidisk.HardySpace ι E) hiso hdc]
  ext f
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, coe_coe,
    HardyMultidisk.mem_iInf_ker_coordShift_adjoint_iff, LinearMap.mem_range,
    LinearIsometry.coe_toLinearMap, HardyMultidisk.constVecCLM_apply]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, he.symm⟩, fun ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩

/-- For `HardyMultidisk.coordShift ι E`, `defectSq` projects each `f` to `constVec ι (f 0)`. -/
theorem defectSq_coordShift_apply {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : HardyMultidisk.HardySpace ι E) :
    defectSq (HardyMultidisk.coordShift ι E) f = HardyMultidisk.constVec ι (f 0) := by
  have hiso : ∀ i : ι, Isometry (HardyMultidisk.coordShift ι E i) :=
    fun i ↦ HardyMultidisk.isometry_coordShift i
  have hdc : IsDoublyCommuting (HardyMultidisk.coordShift ι E) := isDoublyCommuting_iff.mpr
    ⟨HardyMultidisk.coordShift_comm, fun _ _ hij ↦ HardyMultidisk.coordShift_doublyCommuting hij⟩
  rw [defectSq_eq_starProjection_defectSpace (H := HardyMultidisk.HardySpace ι E) hiso hdc]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := defectSpace (HardyMultidisk.coordShift ι E)) ?_ fun w hw ↦ ?_
  · rw [defectSpace_coordShift]; exact ⟨f 0, rfl⟩
  · rw [defectSpace_coordShift] at hw; rcases hw with ⟨e, rfl⟩
    change ⟪f - HardyMultidisk.constVec ι (f 0), HardyMultidisk.constVec ι e⟫_ℂ = 0
    rw [HardyMultidisk.constVec_def, HardyMultidisk.constVec_def, inner_sub_left,
      HardyMultidisk.inner_monomialVec_right, HardyMultidisk.inner_monomialVec_right,
      HardyMultidisk.monomialVec_apply_self, sub_self]

/-- The multidisk coordinate shifts `HardyMultidisk.coordShift ι E` are of Beurling type. -/
theorem isBeurlingType_coordShift {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : IsBeurlingType (HardyMultidisk.coordShift ι E) := by
  rw [isBeurlingType_iff_beurlingSubspace_eq_top, eq_top_iff]
  have hle : Submodule.span ℂ {g : HardyMultidisk.HardySpace ι E |
      ∃ α e, g = HardyMultidisk.monomialVec ι α e} ≤
      beurlingSubspace (HardyMultidisk.coordShift ι E) :=
    Submodule.span_le.mpr fun _ ⟨α, e, hr⟩ ↦ by
      rw [hr, SetLike.mem_coe, beurlingSubspace_def]
      refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem α
        ⟨HardyMultidisk.constVec ι e, by rw [defectSpace_coordShift]; exact ⟨e, rfl⟩, ?_⟩)
      simp only [coe_coe, monomialOp_coordShift, HardyMultidisk.constVec_def,
        HardyMultidisk.monomialShift_monomialVec, zero_add]
  intro f _
  exact closure_minimal hle (isClosed_beurlingSubspace _) (HardyMultidisk.dense_span_monomialVec f)

private lemma eq_conj_of_intertwine {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {ι : Type*} {S : ι → H' →L[ℂ] H'} {V : ι → H →L[ℂ] H}
    (U : H' ≃ₗᵢ[ℂ] H) (hU : ∀ i, (U : H' →L[ℂ] H) ∘L S i = V i ∘L (U : H' →L[ℂ] H)) :
    V = fun i ↦ U.conjStarAlgEquiv (S i) := by
  ext i x; rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have h : U (S i (U.symm x)) = V i (U (U.symm x)) := congr($(hU i) (U.symm x))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

/-- A doubly commuting family of isometries `V` on a complex Hilbert space `H` is of Beurling type
iff it is unitarily equivalent to the coordinate shifts on `HardySpace ι (defectSpace V)`. -/
theorem isBeurlingType_iff_exists_unitary_coordShift {ι : Type*} {V : ι → H →L[ℂ] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) :
    IsBeurlingType V ↔
      ∃ U : HardyMultidisk.HardySpace ι (defectSpace V) ≃ₗᵢ[ℂ] H,
        ∀ i, (U : HardyMultidisk.HardySpace ι (defectSpace V) →L[ℂ] H) ∘L
          HardyMultidisk.coordShift ι (defectSpace V) i =
        V i ∘L (U : HardyMultidisk.HardySpace ι (defectSpace V) →L[ℂ] H) :=
  ⟨fun hB ↦ ⟨LinearIsometryEquiv.ofSurjective (beurlingModelIsometry V hiso hdc)
      (LinearMap.range_eq_top.mp ((range_beurlingModelIsometry V hiso hdc).trans
        (isBeurlingType_iff_beurlingSubspace_eq_top.mp hB))),
      beurlingModelIsometry_coordShift V hiso hdc⟩,
   fun ⟨U, hU⟩ ↦ eq_conj_of_intertwine U hU ▸ isBeurlingType_coordShift.conj U⟩

/-- Every Beurling-type doubly commuting family of isometries on a complex Hilbert space is pure. -/
theorem IsBeurlingType.isPure {ι : Type*} {V : ι → H →L[ℂ] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) (hB : IsBeurlingType V) :
    IsPure V := by
  obtain ⟨U, hU⟩ := (isBeurlingType_iff_exists_unitary_coordShift hiso hdc).mp hB
  exact eq_conj_of_intertwine U hU ▸
    (isPure_iff.mpr HardyMultidisk.tendsto_coordShift_adjoint_pow).conj U

/-- Every Beurling-type doubly commuting family of isometries on a complex Hilbert space satisfies
`∑' α, ‖defectOp V (((monomialOp V α)†) x)‖² = ‖x‖²`. -/
theorem IsBeurlingType.hasSum_norm_defectOp_sq {ι : Type*} {V : ι → H →L[ℂ] H}
    (hiso : ∀ i, Isometry (V i)) (hdc : IsDoublyCommuting V) (hB : IsBeurlingType V) (x : H) :
    HasSum (fun α : ι →₀ ℕ ↦ ‖defectOp V (((monomialOp V α)†) x)‖ ^ 2) (‖x‖ ^ 2) := by
  obtain ⟨U, hU⟩ := (isBeurlingType_iff_exists_unitary_coordShift hiso hdc).mp hB
  set S := HardyMultidisk.coordShift ι (defectSpace V)
  have hVeq := eq_conj_of_intertwine U hU
  set f : HardyMultidisk.HardySpace ι (defectSpace V) := U.symm x
  have hsum_f : HasSum (fun α : ι →₀ ℕ ↦ ‖f α‖ ^ 2) (‖x‖ ^ 2) := by
    simpa [f, U.symm.norm_map x] using lp.hasSum_norm (p := 2) (by norm_num) f
  have hdcS : IsDoublyCommuting S := isDoublyCommuting_iff.mpr
    ⟨HardyMultidisk.coordShift_comm, fun _ _ hij ↦ HardyMultidisk.coordShift_doublyCommuting hij⟩
  have hisoS : ∀ i : ι, Isometry (S i) := fun i ↦ HardyMultidisk.isometry_coordShift i
  have hdef : defectOp V = U.conjStarAlgEquiv (defectSq S) := by
    calc defectOp V = defectOp (fun i ↦ U.conjStarAlgEquiv (S i)) := congrArg defectOp hVeq
      _ = U.conjStarAlgEquiv (defectOp S) := defectOp_conj U S
      _ = U.conjStarAlgEquiv (defectSq S) := by
        rw [defectOp_eq_defectSq_of_isDoublyCommuting_isometry
          (H := HardyMultidisk.HardySpace ι (defectSpace V)) hisoS hdcS]
  refine hsum_f.congr_fun fun α ↦ ?_
  have hmon : (monomialOp V α)† =
      U.conjStarAlgEquiv ((HardyMultidisk.monomialShift ι (defectSpace V) α)†) := by
    have hm : monomialOp V α =
        U.conjStarAlgEquiv (HardyMultidisk.monomialShift ι (defectSpace V) α) := by
      calc monomialOp V α = monomialOp (fun i ↦ U.conjStarAlgEquiv (S i)) α :=
            congrArg (fun W ↦ monomialOp W α) hVeq
        _ = U.conjStarAlgEquiv (monomialOp S α) := monomialOp_conj U S α
        _ = U.conjStarAlgEquiv (HardyMultidisk.monomialShift ι (defectSpace V) α) := by
            rw [monomialOp_coordShift]
    rw [hm]; exact (map_star U.conjStarAlgEquiv _).symm
  congr 1
  rw [hdef, hmon, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.norm_map, defectSq_coordShift_apply, HardyMultidisk.norm_constVec,
    HardyMultidisk.monomialShift_adjoint_apply_coe, zero_add]

end ComplexBeurlingModel

section NonVacuityWitnesses

/-- Positive non-vacuity witness for `IsBeurlingType` on `HardySpace (Fin 2) ℂ`. -/
theorem exists_isBeurlingType_witness :
    ∃ V : Fin 2 → HardyMultidisk.HardySpace (Fin 2) ℂ →L[ℂ] HardyMultidisk.HardySpace (Fin 2) ℂ,
      (∀ i, Isometry (V i)) ∧ IsDoublyCommuting V ∧ IsBeurlingType V :=
  ⟨HardyMultidisk.coordShift (Fin 2) ℂ, HardyMultidisk.isometry_coordShift,
    isDoublyCommuting_iff.mpr
      ⟨HardyMultidisk.coordShift_comm, fun _ _ hij ↦ HardyMultidisk.coordShift_doublyCommuting hij⟩,
    isBeurlingType_coordShift⟩

/-- Negative non-vacuity witness for `IsBeurlingType`: the identity pair on
`EuclideanSpace ℂ (Fin 2)` is a doubly commuting pair of isometries not of Beurling type. -/
theorem exists_not_isBeurlingType_witness :
    ∃ V : Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (∀ i, Isometry (V i)) ∧ IsDoublyCommuting V ∧ ¬ IsBeurlingType V := by
  let V : Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun _ ↦ 1
  have hiso : ∀ i, Isometry (V i) := fun _ ↦ isometry_id
  have hdc : IsDoublyCommuting V := isDoublyCommuting_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  refine ⟨V, hiso, hdc, fun hB ↦ ?_⟩
  have hdef_bot : defectSpace V = ⊥ := by
    rw [defectSpace_eq_iInf_ker_adjoint hiso hdc, eq_bot_iff]
    intro x hx
    have h0 := (Submodule.mem_iInf _).mp hx (0 : Fin 2)
    have hx0 : x = 0 := by
      simpa only [V, LinearMap.mem_ker, coe_coe,
        show (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))† = 1 from star_one _,
        one_apply_eq_self] using h0
    simp [hx0]
  have htop_bot : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) = ⊥ :=
    (isBeurlingType_iff_beurlingSubspace_eq_top.mp hB).symm.trans
      (by rw [beurlingSubspace_def, hdef_bot]; simp)
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
      (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) := htop_bot ▸ trivial
  have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = 0 := by simp at hmem
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
  rw [h0, norm_zero] at hnorm; norm_num at hnorm

/-- Non-vacuity witness for `defectSq` and `tailDefect` on `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem exists_tailDefect_witness {𝕜 : Type*} [RCLike 𝕜] :
    ∃ T : ℕ → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      IsCommutingContraction T ∧ IsBrehmerPositive T ∧ IsPure T ∧
      defectSq T = 1 ∧ ∀ n, tailDefect T n = 1 := by
  let T : ℕ → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ 0
  have hT : IsCommutingContraction T := isCommutingContraction_iff.mpr ⟨fun _ ↦ by simp [T],
    fun _ _ ↦ rfl⟩
  have hB : IsBrehmerPositive T := IsBrehmerPositive.of_isDoublyCommuting
    (isCommutingContraction_iff.mp hT).1
    (isDoublyCommuting_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp [T]⟩)
  have hpure : IsPure T := isPure_iff.mpr fun _ _ ↦
    tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ by
      simp [T, zero_pow (Nat.pos_iff_ne_zero.mp hn)])
  have hbr : ∀ F : Finset ℕ, brehmerDefect T F = 1 := fun F ↦ by
    induction F using Finset.induction with
    | empty => simp
    | insert j F hj ih =>
      rw [brehmerDefect_insert (isCommutingContraction_iff.mp hT).2 hj, ih]; simp [T]
  refine ⟨T, hT, hB, hpure,
    (eq_defectSq_of_tendsto hT hB fun _ ↦ by simp [hbr]).symm,
    fun n ↦ (eq_tailDefect_of_tendsto hT hB n fun _ ↦ by simp [hbr]).symm⟩

end NonVacuityWitnesses

end OperatorDilation
