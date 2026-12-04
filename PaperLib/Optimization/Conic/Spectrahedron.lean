module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Spectrahedra and Semidefinite Duality for Spectrahedral Support Functions

This module develops the geometry of real spectrahedra defined by linear matrix inequalities (LMIs)
together with weak duality, complementary slackness, and Slater strong semidefinite duality for
linear support functions over spectrahedra:

1. **Linear matrix pencils and spectrahedra**: affine pencil evaluation
   `Matrix.lmiEval H₀ H u = H₀ + ∑ l, u l • H l`, spectrahedron
   `Matrix.spectrahedron H₀ H = {u | (lmiEval H₀ H u).PosSemidef}`, strict feasibility
   `Matrix.IsLmiStrictlyFeasible H₀ H`, convexity `Matrix.convex_spectrahedron`, and closedness
   `Matrix.isClosed_spectrahedron`.
2. **Weak duality and complementary slackness**: unconditional pointwise weak duality
   `Matrix.spectrahedron_support_weak_duality`, extended-real weak duality
   `Matrix.iSup_spectrahedron_le_iInf_sdp`, and matrix-product complementary slackness
   `Matrix.spectrahedron_support_eq_trace_iff`.
3. **Strong SDP duality and dual attainment under Slater strict feasibility**:
   by lifting a symmetric linear matrix pencil to `ProperCone.psdCone n` on
   `Matrix.SymmFrobenius n` and applying `ProperCone.HasDualSlater`, we prove the exact
   support-bound equivalence `Matrix.forall_mem_spectrahedron_le_iff_exists_posSemidef`,
   real supremum attainment `Matrix.exists_posSemidef_trace_eq_sSup_spectrahedron` and
   `Matrix.sSup_spectrahedron_eq_sInf_sdp`, and unconditional extended-real strong duality
   `Matrix.iSup_spectrahedron_eq_iInf_sdp`.
4. **Nontrivial witnesses and Slater sharpness**: the `2 × 2` Pauli unit-disk spectrahedron
   (membership equivalence, strict feasibility at `0`, and exact `(3, 4, 5)` primal–dual support
   attainment) and a `3 × 3` non-Slater spectrahedron demonstrating a strict finite duality gap
   `0 < 1` when strict feasibility is dropped.

## Main declarations

- `Matrix.lmiEval`, `Matrix.lmiEval_def`, `Matrix.lmiEval_apply`, `Matrix.lmiEval_zero`,
  `Matrix.lmiEval_affine_combo`, `Matrix.isHermitian_lmiEval`, `Matrix.isSymm_lmiEval`,
  `Matrix.continuous_lmiEval`.
- `Matrix.spectrahedron`, `Matrix.spectrahedron_def`, `Matrix.mem_spectrahedron_iff`,
  `Matrix.zero_mem_spectrahedron_iff`, `Matrix.convex_spectrahedron`,
  `Matrix.isClosed_spectrahedron`, `Matrix.IsLmiStrictlyFeasible`,
  `Matrix.isLmiStrictlyFeasible_def`, `Matrix.isLmiStrictlyFeasible_iff`,
  `Matrix.IsLmiStrictlyFeasible.spectrahedron_nonempty`.
- `Matrix.spectrahedron_support_weak_duality`, `Matrix.iSup_spectrahedron_le_iInf_sdp`,
  `Matrix.spectrahedron_support_eq_trace_iff`,
  `Matrix.forall_mem_spectrahedron_le_iff_exists_posSemidef`,
  `Matrix.exists_posSemidef_trace_eq_sSup_spectrahedron`,
  `Matrix.sSup_spectrahedron_eq_sInf_sdp`, `Matrix.iSup_spectrahedron_eq_iInf_sdp`.
- `Matrix.diskLmiH₀`, `Matrix.diskLmiH`, `Matrix.mem_spectrahedron_diskLmi_iff`,
  `Matrix.isLmiStrictlyFeasible_diskLmi`, `Matrix.diskLmi_support_three_four`,
  `Matrix.gapLmiH₀`, `Matrix.gapLmiH`, `Matrix.not_isLmiStrictlyFeasible_gapLmi`,
  `Matrix.gapLmi_slater_sharpness`.
-/

@[expose] public section

namespace Matrix

/-! ### Linear matrix pencils and spectrahedra -/

section LinearMatrixPencil
variable {n ι : Type*} [Fintype ι]

/-- Evaluation of the affine linear matrix pencil $H_0 + \sum_{l \in \iota} u_l H_l$ at
`u : ι → ℝ`. -/
def lmiEval (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) (u : ι → ℝ) : Matrix n n ℝ :=
  H₀ + ∑ l : ι, u l • H l

/-- Definitional formula for `Matrix.lmiEval`. -/
lemma lmiEval_def (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) (u : ι → ℝ) :
    lmiEval H₀ H u = H₀ + ∑ l : ι, u l • H l := rfl

/-- Entry `(i, j)` of `Matrix.lmiEval H₀ H u` equals `H₀ i j + ∑ l, u l * H l i j`. -/
@[simp, grind =] lemma lmiEval_apply (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ)
    (u : ι → ℝ) (i j : n) :
    lmiEval H₀ H u i j = H₀ i j + ∑ l : ι, u l * H l i j := by
  simp [lmiEval_def, Matrix.sum_apply]

/-- Evaluating `Matrix.lmiEval H₀ H` at `0` recovers `H₀`. -/
@[simp] lemma lmiEval_zero (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) :
    lmiEval H₀ H 0 = H₀ := by
  simp [lmiEval_def]

/-- `Matrix.lmiEval H₀ H` preserves affine combinations `a • u + b • v` with `a + b = 1`. -/
theorem lmiEval_affine_combo {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    {u v : ι → ℝ} {a b : ℝ} (hab : a + b = 1) :
    lmiEval H₀ H (a • u + b • v) = a • lmiEval H₀ H u + b • lmiEval H₀ H v := by
  ext i j
  simp only [lmiEval_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply]
  have hsum : ∑ l : ι, (a * u l + b * v l) * H l i j =
      a * (∑ l : ι, u l * H l i j) + b * (∑ l : ι, v l * H l i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  calc H₀ i j + (a * ∑ l : ι, u l * H l i j + b * ∑ l : ι, v l * H l i j)
    _ = (a + b) * H₀ i j + (a * ∑ l : ι, u l * H l i j + b * ∑ l : ι, v l * H l i j) := by
        rw [hab, one_mul]
    _ = a * (H₀ i j + ∑ l : ι, u l * H l i j) + b * (H₀ i j + ∑ l : ι, v l * H l i j) := by
        ring

/-- If `H₀` and every `H l` are Hermitian, then `Matrix.lmiEval H₀ H u` is Hermitian. -/
theorem isHermitian_lmiEval {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian) (u : ι → ℝ) :
    (lmiEval H₀ H u).IsHermitian := by
  rw [lmiEval_def]
  refine hH₀.add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_smul, star_trivial, (hH l).eq]

/-- If `H₀` and every `H l` are symmetric, then `Matrix.lmiEval H₀ H u` is symmetric. -/
theorem isSymm_lmiEval {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsSymm)
    (hH : ∀ l, (H l).IsSymm) (u : ι → ℝ) :
    (lmiEval H₀ H u).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp <|
    isHermitian_lmiEval (Matrix.isHermitian_iff_isSymm.mpr hH₀)
      (fun l ↦ Matrix.isHermitian_iff_isSymm.mpr (hH l)) u

/-- The affine pencil map `u ↦ Matrix.lmiEval H₀ H u` is continuous. -/
theorem continuous_lmiEval (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) :
    Continuous (lmiEval H₀ H) := by
  have h : lmiEval H₀ H = fun u ↦ H₀ + ∑ l : ι, u l • H l := funext (lmiEval_def H₀ H)
  rw [h]
  fun_prop

/-- The spectrahedron $\{u \in \mathbb{R}^\iota : H_0 + \sum_{l \in \iota} u_l H_l \succeq 0\}$
associated with the affine matrix pencil `(H₀, H)`. -/
def spectrahedron (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) : Set (ι → ℝ) :=
  {u | (lmiEval H₀ H u).PosSemidef}

/-- Definitional set equality for `Matrix.spectrahedron`. -/
lemma spectrahedron_def (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) :
    spectrahedron H₀ H = {u | (lmiEval H₀ H u).PosSemidef} := rfl

/-- Membership in `Matrix.spectrahedron H₀ H` means `(lmiEval H₀ H u).PosSemidef`. -/
@[simp, grind =] lemma mem_spectrahedron_iff {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    {u : ι → ℝ} :
    u ∈ spectrahedron H₀ H ↔ (lmiEval H₀ H u).PosSemidef := .rfl

/-- `0` belongs to `Matrix.spectrahedron H₀ H` if and only if `H₀` is positive semidefinite. -/
theorem zero_mem_spectrahedron_iff {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ} :
    (0 : ι → ℝ) ∈ spectrahedron H₀ H ↔ H₀.PosSemidef := by
  rw [mem_spectrahedron_iff, lmiEval_zero]

/-- Every spectrahedron `Matrix.spectrahedron H₀ H` is convex in `ι → ℝ`. -/
theorem convex_spectrahedron (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) :
    Convex ℝ (spectrahedron H₀ H) := by
  intro u hu v hv a b ha hb hab
  rw [mem_spectrahedron_iff, lmiEval_affine_combo hab]
  exact (hu.smul ha).add (hv.smul hb)

/-- Every spectrahedron `Matrix.spectrahedron H₀ H` is closed in `ι → ℝ`. -/
theorem isClosed_spectrahedron (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) :
    IsClosed (spectrahedron H₀ H) :=
  isClosed_setOfPred_posSemidef.preimage (continuous_lmiEval H₀ H)

/-- Slater strict feasibility for the linear matrix inequality `(H₀, H)`: existence of
`u₀ : ι → ℝ` such that `lmiEval H₀ H u₀` is positive definite. -/
def IsLmiStrictlyFeasible (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) : Prop :=
  ∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef

/-- Definitional equality for `Matrix.IsLmiStrictlyFeasible`. -/
lemma isLmiStrictlyFeasible_def (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ) :
    IsLmiStrictlyFeasible H₀ H = (∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef) := rfl

/-- Characterization of `Matrix.IsLmiStrictlyFeasible` as existence of a positive-definite pencil
evaluation. -/
@[simp, grind =] lemma isLmiStrictlyFeasible_iff {H₀ : Matrix n n ℝ}
    {H : ι → Matrix n n ℝ} :
    IsLmiStrictlyFeasible H₀ H ↔ ∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef := .rfl

/-- Strict feasibility of `(H₀, H)` implies nonemptiness of `Matrix.spectrahedron H₀ H`. -/
theorem IsLmiStrictlyFeasible.spectrahedron_nonempty {H₀ : Matrix n n ℝ}
    {H : ι → Matrix n n ℝ} (h : IsLmiStrictlyFeasible H₀ H) :
    (spectrahedron H₀ H).Nonempty :=
  let ⟨u₀, hu₀⟩ := h
  ⟨u₀, hu₀.posSemidef⟩

end LinearMatrixPencil

/-! ### Conic duality bridge on `Matrix.SymmFrobenius` -/

section ConicBridge
variable {n ι : Type*} [Fintype n] [Fintype ι]

private noncomputable def lmiNegTraceCLM (H : ι → Matrix n n ℝ) :
    SymmFrobenius n →L[ℝ] EuclideanSpace ℝ ι :=
  let L : SymmFrobenius n →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun Z := WithLp.toLp 2 fun l ↦ -((H l * Z.toMatrix).trace)
      map_add' Z₁ Z₂ := by
        ext l
        simp only [WithLp.ofLp_add, Pi.add_apply, map_add, Matrix.mul_add, Matrix.trace_add]
        ring
      map_smul' r Z := by
        ext l
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_smul, Matrix.mul_smul,
          Matrix.trace_smul, RingHom.id_apply]
        ring }
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

private lemma lmiNegTraceCLM_apply (H : ι → Matrix n n ℝ) (Z : SymmFrobenius n) (l : ι) :
    (lmiNegTraceCLM H Z).ofLp l = -((H l * Z.toMatrix).trace) := rfl

private lemma adjoint_lmiNegTraceCLM_toMatrix {H : ι → Matrix n n ℝ}
    (hH : ∀ l, (H l).IsHermitian) (y : EuclideanSpace ℝ ι) :
    ((lmiNegTraceCLM H).adjoint y).toMatrix = -(∑ l : ι, y.ofLp l • H l) := by
  let S : SymmFrobenius n :=
    -(∑ l : ι, y.ofLp l •
      SymmFrobenius.ofIsSymm (H l) (Matrix.isHermitian_iff_isSymm.mp (hH l)))
  have hAdj : (lmiNegTraceCLM H).adjoint y = S := by
    refine ext_inner_right ℝ fun Z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
    dsimp only [S]
    rw [inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, SymmFrobenius.inner_eq_trace_mul,
      SymmFrobenius.toMatrix_ofIsSymm]
    simp only [RCLike.inner_apply, conj_trivial, lmiNegTraceCLM_apply]
    ring
  rw [hAdj]
  simp only [S, map_neg, map_sum, map_smul, SymmFrobenius.toMatrix_ofIsSymm]

private lemma toMatrix_ofIsSymm_sub_adjoint_lmiNegTraceCLM {H₀ : Matrix n n ℝ}
    {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (y : EuclideanSpace ℝ ι) :
    (SymmFrobenius.ofIsSymm H₀ (Matrix.isHermitian_iff_isSymm.mp hH₀) -
      (lmiNegTraceCLM H).adjoint y).toMatrix = lmiEval H₀ H y.ofLp := by
  rw [map_sub, SymmFrobenius.toMatrix_ofIsSymm, adjoint_lmiNegTraceCLM_toMatrix hH, sub_neg_eq_add,
    lmiEval_def]

private lemma mem_dualFeasible_lmiNegTraceCLM_iff {H₀ : Matrix n n ℝ}
    {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (y : EuclideanSpace ℝ ι) :
    y ∈ (ProperCone.psdCone n).dualFeasible (lmiNegTraceCLM H)
        (SymmFrobenius.ofIsSymm H₀ (Matrix.isHermitian_iff_isSymm.mp hH₀)) ↔
      y.ofLp ∈ spectrahedron H₀ H := by
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff,
    toMatrix_ofIsSymm_sub_adjoint_lmiNegTraceCLM hH₀ hH, mem_spectrahedron_iff]

private lemma hasDualSlater_lmiNegTraceCLM_iff {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian) :
    (ProperCone.psdCone n).HasDualSlater (lmiNegTraceCLM H)
        (SymmFrobenius.ofIsSymm H₀ (Matrix.isHermitian_iff_isSymm.mp hH₀)) ↔
      ∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef := by
  rw [ProperCone.hasDualSlater_iff, ProperCone.innerDual_psdCone]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.ofLp, ?_⟩, fun ⟨u₀, hu₀⟩ ↦ ⟨WithLp.toLp 2 u₀, ?_⟩⟩
  · rwa [ProperCone.mem_interior_psdCone_iff,
      toMatrix_ofIsSymm_sub_adjoint_lmiNegTraceCLM hH₀ hH] at hy
  · rw [ProperCone.mem_interior_psdCone_iff, toMatrix_ofIsSymm_sub_adjoint_lmiNegTraceCLM hH₀ hH,
      WithLp.ofLp_toLp]
    exact hu₀

private lemma inner_toLp_eq_sum (a : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ ι) y = ∑ l : ι, a l * y.ofLp l := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma dualOptVal_lmiNegTraceCLM_eq_iSup {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian) (a : ι → ℝ) :
    (ProperCone.psdCone n).dualOptVal (lmiNegTraceCLM H) (WithLp.toLp 2 a)
        (SymmFrobenius.ofIsSymm H₀ (Matrix.isHermitian_iff_isSymm.mp hH₀)) =
      ⨆ u ∈ spectrahedron H₀ H, ((∑ l : ι, a l * u l : ℝ) : EReal) := by
  rw [ProperCone.dualOptVal_def, ← sSup_image]
  congr 1
  ext v
  simp only [Set.mem_image, mem_dualFeasible_lmiNegTraceCLM_iff hH₀ hH, inner_toLp_eq_sum]
  exact ⟨fun ⟨y, hy, hv⟩ ↦ ⟨y.ofLp, hy, hv⟩,
    fun ⟨u, hu, hv⟩ ↦ ⟨WithLp.toLp 2 u, hu, hv⟩⟩

private lemma primalOptVal_lmiNegTraceCLM_eq_iInf {H₀ : Matrix n n ℝ}
    {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsHermitian) (a : ι → ℝ) :
    (ProperCone.psdCone n).primalOptVal (lmiNegTraceCLM H) (WithLp.toLp 2 a)
        (SymmFrobenius.ofIsSymm H₀ (Matrix.isHermitian_iff_isSymm.mp hH₀)) =
      ⨅ Z ∈ {Z : Matrix n n ℝ | Z.PosSemidef ∧ ∀ l : ι, (H l * Z).trace + a l = 0},
        (((H₀ * Z).trace : ℝ) : EReal) := by
  rw [ProperCone.primalOptVal_def, ← sInf_image]
  congr 1
  ext v
  simp only [Set.mem_image, ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff,
    SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨Z, ⟨hZ, hAZ⟩, rfl⟩
    refine ⟨Z.toMatrix, ⟨hZ, fun l ↦ ?_⟩, rfl⟩
    have hl : -((H l * Z.toMatrix).trace) = a l := by
      simpa only [lmiNegTraceCLM_apply, WithLp.ofLp_toLp] using
        congrFun (congrArg WithLp.ofLp hAZ) l
    linarith
  · rintro ⟨Z, ⟨hZ, hZa⟩, rfl⟩
    refine ⟨SymmFrobenius.ofIsSymm Z (Matrix.isHermitian_iff_isSymm.mp hZ.isHermitian),
      ⟨hZ, ?_⟩, rfl⟩
    ext l
    simp only [lmiNegTraceCLM_apply, SymmFrobenius.toMatrix_ofIsSymm]
    linarith [hZa l]

end ConicBridge

/-! ### Weak and strong SDP duality for spectrahedral support functions -/

section SpectrahedronDuality
variable {n ι : Type*} [Fintype n] [Fintype ι]

private lemma trace_lmiEval_mul_eq {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    {a : ι → ℝ} {Z : Matrix n n ℝ} (hZa : ∀ l : ι, (H l * Z).trace + a l = 0) (u : ι → ℝ) :
    (lmiEval H₀ H u * Z).trace = (H₀ * Z).trace - ∑ l : ι, a l * u l := by
  rw [lmiEval_def, Matrix.add_mul, Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
  have hsum : ∑ l : ι, ((u l • H l) * Z).trace = -∑ l : ι, a l * u l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hl : (H l * Z).trace = -a l := by linarith [hZa l]
    rw [hl]
    ring
  rw [hsum, sub_eq_add_neg]

/-- **Weak SDP duality for spectrahedral support functions**: for any `u ∈ spectrahedron H₀ H`
and any dual-feasible `Z ≽ 0` with `trace (H l * Z) + a l = 0`, we have
`∑ l, a l * u l ≤ (H₀ * Z).trace`. -/
theorem spectrahedron_support_weak_duality {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    {a u : ι → ℝ} {Z : Matrix n n ℝ}
    (hu : u ∈ spectrahedron H₀ H) (hZ : Z.PosSemidef)
    (hZa : ∀ l : ι, (H l * Z).trace + a l = 0) :
    ∑ l : ι, a l * u l ≤ (H₀ * Z).trace := by
  have hnn : 0 ≤ (lmiEval H₀ H u * Z).trace := hu.trace_mul_nonneg hZ
  rw [trace_lmiEval_mul_eq hZa] at hnn
  linarith

/-- Unconditional extended-real weak duality between the spectrahedral support function and its
semidefinite dual program. -/
theorem iSup_spectrahedron_le_iInf_sdp (H₀ : Matrix n n ℝ) (H : ι → Matrix n n ℝ)
    (a : ι → ℝ) :
    (⨆ u ∈ spectrahedron H₀ H, ((∑ l : ι, a l * u l : ℝ) : EReal)) ≤
      ⨅ Z ∈ {Z : Matrix n n ℝ | Z.PosSemidef ∧ ∀ l : ι, (H l * Z).trace + a l = 0},
        (((H₀ * Z).trace : ℝ) : EReal) := by
  refine iSup₂_le fun u hu ↦ le_iInf₂ fun Z hZ ↦ ?_
  exact EReal.coe_le_coe_iff.mpr (spectrahedron_support_weak_duality hu hZ.1 hZ.2)

/-- **Complementary slackness for spectrahedral support functions**: for primal-feasible
`u ∈ spectrahedron H₀ H` and dual-feasible `Z ≽ 0` with `trace (H l * Z) + a l = 0`, zero
duality gap `∑ l, a l * u l = (H₀ * Z).trace` holds if and only if `lmiEval H₀ H u * Z = 0`. -/
theorem spectrahedron_support_eq_trace_iff {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ}
    {a u : ι → ℝ} {Z : Matrix n n ℝ}
    (hu : u ∈ spectrahedron H₀ H) (hZ : Z.PosSemidef)
    (hZa : ∀ l : ι, (H l * Z).trace + a l = 0) :
    ∑ l : ι, a l * u l = (H₀ * Z).trace ↔ lmiEval H₀ H u * Z = 0 := by
  rw [← hu.trace_mul_eq_zero_iff hZ, trace_lmiEval_mul_eq hZa, sub_eq_zero, eq_comm]

/-- **Strong SDP duality (support-bound characterization)** under Slater strict feasibility:
for symmetric `H₀`, `H l` admitting `u₀` with `(lmiEval H₀ H u₀).PosDef`, a linear functional
`u ↦ ∑ l, a l * u l` is bounded above by `t : ℝ` on `spectrahedron H₀ H` iff there exists
`Z ≽ 0` satisfying `∀ l, (H l * Z).trace + a l = 0` and `(H₀ * Z).trace ≤ t`. -/
theorem forall_mem_spectrahedron_le_iff_exists_posSemidef
    {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsHermitian)
    (hH : ∀ l, (H l).IsHermitian) (hSlater : ∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef)
    (a : ι → ℝ) (t : ℝ) :
    (∀ u ∈ spectrahedron H₀ H, ∑ l : ι, a l * u l ≤ t) ↔
      ∃ Z : Matrix n n ℝ,
        Z.PosSemidef ∧ (∀ l : ι, (H l * Z).trace + a l = 0) ∧ (H₀ * Z).trace ≤ t := by
  refine ⟨fun hle ↦ ?_, fun ⟨Z, hZ, hZa, ht⟩ u hu ↦
    (spectrahedron_support_weak_duality hu hZ hZa).trans ht⟩
  let c : SymmFrobenius n := SymmFrobenius.ofIsSymm H₀ (Matrix.isHermitian_iff_isSymm.mp hH₀)
  let A : SymmFrobenius n →L[ℝ] EuclideanSpace ℝ ι := lmiNegTraceCLM H
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  have hD : (ProperCone.psdCone n).HasDualSlater A c :=
    (hasDualSlater_lmiNegTraceCLM_iff hH₀ hH).mpr hSlater
  have hd_le : (ProperCone.psdCone n).dualOptVal A b c ≤ (t : EReal) := by
    rw [ProperCone.dualOptVal_le_iff]
    intro y hy
    rw [mem_dualFeasible_lmiNegTraceCLM_iff hH₀ hH] at hy
    rw [inner_toLp_eq_sum]
    exact EReal.coe_le_coe_iff.mpr (hle y.ofLp hy)
  obtain ⟨Z, hZopt, hZval⟩ :=
    hD.exists_isPrimalOptimal_of_dualOptVal_lt_top (hd_le.trans_lt (EReal.coe_lt_top t))
  refine ⟨Z.toMatrix, hZopt.1.1, fun l ↦ ?_, ?_⟩
  · have hl : -((H l * Z.toMatrix).trace) = a l := by
      simpa only [A, b, lmiNegTraceCLM_apply, WithLp.ofLp_toLp] using
        congrFun (congrArg WithLp.ofLp hZopt.1.2) l
    linarith
  · have htr : ((H₀ * Z.toMatrix).trace : EReal) ≤ (t : EReal) := by
      have hcz : inner ℝ c Z = (H₀ * Z.toMatrix).trace := by
        rw [SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm]
      rw [← hcz, hZval]
      exact hd_le
    exact EReal.coe_le_coe_iff.mp htr

/-- **Exact dual SDP attainment** for a bounded spectrahedral support function under Slater
strict feasibility: whenever `u ↦ ∑ l, a l * u l` is bounded above on `spectrahedron H₀ H`,
there exists `Z ≽ 0` with `∀ l, (H l * Z).trace + a l = 0` whose objective `(H₀ * Z).trace`
equals `sSup ((fun u ↦ ∑ l, a l * u l) '' spectrahedron H₀ H)`. -/
theorem exists_posSemidef_trace_eq_sSup_spectrahedron
    {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsHermitian)
    (hH : ∀ l, (H l).IsHermitian) (hSlater : ∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef)
    (a : ι → ℝ)
    (hbdd : BddAbove ((fun u ↦ ∑ l : ι, a l * u l) '' spectrahedron H₀ H)) :
    ∃ Z : Matrix n n ℝ,
      Z.PosSemidef ∧ (∀ l : ι, (H l * Z).trace + a l = 0) ∧
        (H₀ * Z).trace = sSup ((fun u ↦ ∑ l : ι, a l * u l) '' spectrahedron H₀ H) := by
  let S : Set ℝ := (fun u ↦ ∑ l : ι, a l * u l) '' spectrahedron H₀ H
  have hSne : S.Nonempty :=
    let ⟨u₀, hu₀⟩ := hSlater
    ⟨∑ l : ι, a l * u₀ l, u₀, hu₀.posSemidef, rfl⟩
  have hle : ∀ u ∈ spectrahedron H₀ H, ∑ l : ι, a l * u l ≤ sSup S := fun u hu ↦
    le_csSup hbdd ⟨u, hu, rfl⟩
  obtain ⟨Z, hZ, hZa, hZle⟩ :=
    (forall_mem_spectrahedron_le_iff_exists_posSemidef hH₀ hH hSlater a (sSup S)).mp hle
  refine ⟨Z, hZ, hZa, le_antisymm hZle (csSup_le hSne ?_)⟩
  rintro _ ⟨u, hu, rfl⟩
  exact spectrahedron_support_weak_duality hu hZ hZa

/-- **Real strong SDP duality** for a bounded spectrahedral support function under Slater strict
feasibility: the real supremum of `u ↦ ∑ l, a l * u l` over `spectrahedron H₀ H` equals the
real infimum of `(H₀ * Z).trace` over `{Z | Z.PosSemidef ∧ ∀ l, (H l * Z).trace + a l = 0}`. -/
theorem sSup_spectrahedron_eq_sInf_sdp
    {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsHermitian)
    (hH : ∀ l, (H l).IsHermitian) (hSlater : ∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef)
    (a : ι → ℝ)
    (hbdd : BddAbove ((fun u ↦ ∑ l : ι, a l * u l) '' spectrahedron H₀ H)) :
    sSup ((fun u ↦ ∑ l : ι, a l * u l) '' spectrahedron H₀ H) =
      sInf ((fun Z : Matrix n n ℝ ↦ (H₀ * Z).trace) ''
        {Z : Matrix n n ℝ | Z.PosSemidef ∧ ∀ l : ι, (H l * Z).trace + a l = 0}) := by
  obtain ⟨Z₀, hZ₀, hZ₀a, hZ₀eq⟩ :=
    exists_posSemidef_trace_eq_sSup_spectrahedron hH₀ hH hSlater a hbdd
  have hDne : ((fun Z : Matrix n n ℝ ↦ (H₀ * Z).trace) ''
      {Z : Matrix n n ℝ | Z.PosSemidef ∧ ∀ l : ι, (H l * Z).trace + a l = 0}).Nonempty :=
    ⟨(H₀ * Z₀).trace, Z₀, ⟨hZ₀, hZ₀a⟩, rfl⟩
  have hDbdd : BddBelow ((fun Z : Matrix n n ℝ ↦ (H₀ * Z).trace) ''
      {Z : Matrix n n ℝ | Z.PosSemidef ∧ ∀ l : ι, (H l * Z).trace + a l = 0}) := by
    obtain ⟨u₀, hu₀⟩ := hSlater
    refine ⟨∑ l : ι, a l * u₀ l, ?_⟩
    rintro _ ⟨Z, ⟨hZ, hZa⟩, rfl⟩
    exact spectrahedron_support_weak_duality hu₀.posSemidef hZ hZa
  have hPne : ((fun u ↦ ∑ l : ι, a l * u l) '' spectrahedron H₀ H).Nonempty :=
    let ⟨u₀, hu₀⟩ := hSlater
    ⟨∑ l : ι, a l * u₀ l, u₀, hu₀.posSemidef, rfl⟩
  refine le_antisymm (le_csInf hDne ?_) ?_
  · rintro _ ⟨Z, ⟨hZ, hZa⟩, rfl⟩
    refine csSup_le hPne ?_
    rintro _ ⟨u, hu, rfl⟩
    exact spectrahedron_support_weak_duality hu hZ hZa
  · rw [← hZ₀eq]
    exact csInf_le hDbdd ⟨Z₀, ⟨hZ₀, hZ₀a⟩, rfl⟩

/-- **Unconditional extended-real strong SDP duality** under Slater strict feasibility (holding
without any boundedness hypothesis, including when both sides equal `⊤`): the extended-real
supremum over `spectrahedron H₀ H` equals the extended-real dual SDP infimum. -/
theorem iSup_spectrahedron_eq_iInf_sdp
    {H₀ : Matrix n n ℝ} {H : ι → Matrix n n ℝ} (hH₀ : H₀.IsHermitian)
    (hH : ∀ l, (H l).IsHermitian) (hSlater : ∃ u₀ : ι → ℝ, (lmiEval H₀ H u₀).PosDef)
    (a : ι → ℝ) :
    (⨆ u ∈ spectrahedron H₀ H, ((∑ l : ι, a l * u l : ℝ) : EReal)) =
      ⨅ Z ∈ {Z : Matrix n n ℝ | Z.PosSemidef ∧ ∀ l : ι, (H l * Z).trace + a l = 0},
        (((H₀ * Z).trace : ℝ) : EReal) := by
  have hD : (ProperCone.psdCone n).HasDualSlater (lmiNegTraceCLM H)
      (SymmFrobenius.ofIsSymm H₀ (Matrix.isHermitian_iff_isSymm.mp hH₀)) :=
    (hasDualSlater_lmiNegTraceCLM_iff hH₀ hH).mpr hSlater
  rw [← dualOptVal_lmiNegTraceCLM_eq_iSup hH₀ hH a,
    ← primalOptVal_lmiNegTraceCLM_eq_iInf hH₀ a]
  exact hD.dualOptVal_eq_primalOptVal

end SpectrahedronDuality

/-! ### Concrete witnesses and Slater sharpness counterexample -/

section Witnesses

/-- Constant matrix `I₂` of the `2 × 2` Pauli unit-disk spectrahedron. -/
def diskLmiH₀ : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Linear pencil matrices `H₀ = [[1, 0], [0, -1]]` and `H₁ = [[0, 1], [1, 0]]` of the `2 × 2`
unit-disk spectrahedron. -/
def diskLmiH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | _, _ => 0
  | 1 => Matrix.of fun i j ↦ match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => 0

private lemma isHermitian_diskLmiH₀ : diskLmiH₀.IsHermitian := Matrix.isHermitian_one

private lemma isHermitian_diskLmiH (l : Fin 2) : (diskLmiH l).IsHermitian := by
  ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [diskLmiH]

private lemma diskLmi_quad (u x : Fin 2 → ℝ) :
    star x ⬝ᵥ (lmiEval diskLmiH₀ diskLmiH u).mulVec x =
      (1 + u 0) * x 0 ^ 2 + 2 * u 1 * x 0 * x 1 + (1 - u 0) * x 1 ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, lmiEval_apply, diskLmiH₀,
    diskLmiH, Matrix.one_apply, Matrix.of_apply]
  norm_num
  ring

/-- The `2 × 2` Pauli spectrahedron `spectrahedron diskLmiH₀ diskLmiH` is the closed Euclidean
unit disk `{u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 ≤ 1}`. -/
theorem mem_spectrahedron_diskLmi_iff {u : Fin 2 → ℝ} :
    u ∈ spectrahedron diskLmiH₀ diskLmiH ↔ u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
  rw [mem_spectrahedron_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun hle ↦ ⟨isHermitian_lmiEval isHermitian_diskLmiH₀
      isHermitian_diskLmiH u, fun x ↦ ?_⟩⟩
  · have h0 : 0 ≤ 1 + u 0 := by
      have h := hq ![1, 0]
      rw [diskLmi_quad] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      linarith
    rcases eq_or_lt_of_le h0 with h0eq | h0pos
    · have hu0 : u 0 = -1 := by linarith
      have hu1 : u 1 = 0 := by
        by_contra hu1ne
        have h := hq ![-(2 / u 1), 1]
        rw [diskLmi_quad] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hu0] at h
        have hc : u 1 * (2 / u 1) = 2 := by field_simp
        nlinarith
      nlinarith
    · have h := hq ![-u 1, 1 + u 0]
      rw [diskLmi_quad] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      have hfac : (1 + u 0) * (-u 1) ^ 2 + 2 * u 1 * (-u 1) * (1 + u 0) +
          (1 - u 0) * (1 + u 0) ^ 2 = (1 + u 0) * (1 - (u 0 ^ 2 + u 1 ^ 2)) := by ring
      rw [hfac] at h
      nlinarith
  · rw [diskLmi_quad]
    have h0 : 0 ≤ 1 + u 0 := by nlinarith
    rcases eq_or_lt_of_le h0 with h0eq | h0pos
    · have hu0 : u 0 = -1 := by linarith
      have hu1 : u 1 = 0 := by nlinarith
      rw [hu0, hu1]
      nlinarith [sq_nonneg (x 1)]
    · have hmul : (1 + u 0) * ((1 + u 0) * x 0 ^ 2 + 2 * u 1 * x 0 * x 1 +
          (1 - u 0) * x 1 ^ 2) =
          ((1 + u 0) * x 0 + u 1 * x 1) ^ 2 + (1 - (u 0 ^ 2 + u 1 ^ 2)) * x 1 ^ 2 := by ring
      have hnn : 0 ≤ ((1 + u 0) * x 0 + u 1 * x 1) ^ 2 + (1 - (u 0 ^ 2 + u 1 ^ 2)) * x 1 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      nlinarith

/-- The unit-disk spectrahedron satisfies Slater strict feasibility at `u₀ = 0`. -/
theorem isLmiStrictlyFeasible_diskLmi : IsLmiStrictlyFeasible diskLmiH₀ diskLmiH :=
  ⟨0, by rw [lmiEval_zero]; exact Matrix.PosDef.one⟩

/-- Exact Pythagorean `(3, 4, 5)` support-function duality witness on the unit-disk spectrahedron:
for `a = ![3, 4]`, the support supremum is `5`, attained both primally at `u = ![3/5, 4/5]` and
dually at the rank-one matrix `Z = [[1, -2], [-2, 4]]`. -/
theorem diskLmi_support_three_four :
    let a : Fin 2 → ℝ := ![3, 4]
    let u : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => -2
      | 1, 0 => -2
      | 1, 1 => 4
    u ∈ spectrahedron diskLmiH₀ diskLmiH ∧ Z.PosSemidef ∧
      (∀ l : Fin 2, (diskLmiH l * Z).trace + a l = 0) ∧
      ∑ l : Fin 2, a l * u l = 5 ∧ (diskLmiH₀ * Z).trace = 5 ∧
      sSup ((fun w ↦ ∑ l : Fin 2, a l * w l) '' spectrahedron diskLmiH₀ diskLmiH) = 5 := by
  intro a u Z
  have hu : u ∈ spectrahedron diskLmiH₀ diskLmiH := by
    rw [mem_spectrahedron_diskLmi_iff]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hZ : Z.PosSemidef := by
    have hZeq : Z = Matrix.vecMulVec ![1, -2] (star ![1, -2]) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Z, Matrix.vecMulVec_apply]
    rw [hZeq]
    exact Matrix.posSemidef_vecMulVec_self_star ![1, -2]
  have hZa : ∀ l : Fin 2, (diskLmiH l * Z).trace + a l = 0 := by
    intro l
    fin_cases l <;>
      norm_num [diskLmiH, Z, a, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hau : ∑ l : Fin 2, a l * u l = 5 := by
    norm_num [a, u, Fin.sum_univ_two]
  have htr : (diskLmiH₀ * Z).trace = 5 := by
    norm_num [diskLmiH₀, Z, Matrix.trace, Fin.sum_univ_two]
  have hsup :
      sSup ((fun w ↦ ∑ l : Fin 2, a l * w l) '' spectrahedron diskLmiH₀ diskLmiH) = 5 := by
    refine le_antisymm (csSup_le ⟨5, u, hu, hau⟩ ?_) ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact (spectrahedron_support_weak_duality hw hZ hZa).trans_eq htr
    · refine le_csSup ⟨5, ?_⟩ ⟨u, hu, hau⟩
      rintro _ ⟨w, hw, rfl⟩
      exact (spectrahedron_support_weak_duality hw hZ hZa).trans_eq htr
  exact ⟨hu, hZ, hZa, hau, htr, hsup⟩

/-- Constant matrix `E₁₁` of the `3 × 3` non-Slater spectrahedron exhibiting a strict SDP
duality gap. -/
def gapLmiH₀ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Linear pencil matrices `H₀ = -E₀₀` and `H₁ = -(E₁₁ + E₀₂ + E₂₀)` of the `3 × 3`
non-Slater spectrahedron. -/
def gapLmiH : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
  | 1 => Matrix.of fun i j ↦
      if (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 else 0

/-- The `3 × 3` pencil `(gapLmiH₀, gapLmiH)` fails Slater strict feasibility: its `(2, 2)`
diagonal entry is identically `0` for all `u : Fin 2 → ℝ`. -/
theorem not_isLmiStrictlyFeasible_gapLmi : ¬ IsLmiStrictlyFeasible gapLmiH₀ gapLmiH := by
  rintro ⟨u₀, hpd⟩
  let e₂ : Fin 3 → ℝ := ![0, 0, 1]
  have he₂ : e₂ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 2)
  have hpos := hpd.dotProduct_mulVec_pos he₂
  have hzero : star e₂ ⬝ᵥ (lmiEval gapLmiH₀ gapLmiH u₀).mulVec e₂ = 0 := by
    simp [e₂, gapLmiH₀, gapLmiH, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Fin.sum_univ_two]
  linarith

/-- **Sharpness of Slater strict feasibility in spectrahedral support duality**: for the symmetric
`3 × 3` pencil `(gapLmiH₀, gapLmiH)` and `a = ![0, 1]`, both the spectrahedron and the dual SDP
are nonempty, every `u ∈ spectrahedron gapLmiH₀ gapLmiH` satisfies `∑ l, a l * u l ≤ 0`, yet
every dual-feasible `Z ≽ 0` satisfies `(gapLmiH₀ * Z).trace = 1 > 0`, refuting the strong-duality
equivalence when Slater fails. -/
theorem gapLmi_slater_sharpness :
    let a : Fin 2 → ℝ := ![0, 1]
    gapLmiH₀.IsHermitian ∧ (∀ l : Fin 2, (gapLmiH l).IsHermitian) ∧
      (0 : Fin 2 → ℝ) ∈ spectrahedron gapLmiH₀ gapLmiH ∧
      (∀ u ∈ spectrahedron gapLmiH₀ gapLmiH, ∑ l : Fin 2, a l * u l ≤ 0) ∧
      (∃ Z : Matrix (Fin 3) (Fin 3) ℝ,
        Z.PosSemidef ∧ ∀ l : Fin 2, (gapLmiH l * Z).trace + a l = 0) ∧
      (∀ Z : Matrix (Fin 3) (Fin 3) ℝ,
        Z.PosSemidef → (∀ l : Fin 2, (gapLmiH l * Z).trace + a l = 0) →
          (gapLmiH₀ * Z).trace = 1) ∧
      ¬ ∃ Z : Matrix (Fin 3) (Fin 3) ℝ,
        Z.PosSemidef ∧ (∀ l : Fin 2, (gapLmiH l * Z).trace + a l = 0) ∧
          (gapLmiH₀ * Z).trace ≤ 0 := by
  intro a
  have hH₀ : gapLmiH₀.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gapLmiH₀]
  have hH : ∀ l : Fin 2, (gapLmiH l).IsHermitian := by
    intro l; ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [gapLmiH]
  have h0mem : (0 : Fin 2 → ℝ) ∈ spectrahedron gapLmiH₀ gapLmiH := by
    rw [zero_mem_spectrahedron_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH₀, fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ gapLmiH₀.mulVec x = x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, gapLmiH₀,
        Matrix.of_apply]
      norm_num
      ring
    rw [hq]
    exact sq_nonneg (x 1)
  have hprimal : ∀ u ∈ spectrahedron gapLmiH₀ gapLmiH, ∑ l : Fin 2, a l * u l ≤ 0 := by
    intro u hu
    have hu1 : u 1 = 0 := by
      by_contra hu1ne
      let β : ℝ := (|u 0| + 1) / (2 * u 1)
      let x : Fin 3 → ℝ := ![1, 0, β]
      have hq := hu.dotProduct_mulVec_nonneg x
      have hval : star x ⬝ᵥ (lmiEval gapLmiH₀ gapLmiH u).mulVec x =
          -u 0 - 2 * β * u 1 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
          lmiEval_apply, gapLmiH₀, gapLmiH, Matrix.of_apply, x, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num
        ring
      have hcancel : 2 * β * u 1 = |u 0| + 1 := by dsimp [β]; field_simp
      linarith [neg_le_abs (u 0)]
    simp [a, Fin.sum_univ_two, hu1]
  have hdualFeas : ∃ Z : Matrix (Fin 3) (Fin 3) ℝ,
      Z.PosSemidef ∧ ∀ l : Fin 2, (gapLmiH l * Z).trace + a l = 0 := by
    refine ⟨gapLmiH₀, zero_mem_spectrahedron_iff.mp h0mem, fun l ↦ ?_⟩
    fin_cases l <;>
      simp [gapLmiH, gapLmiH₀, a, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have hdualEq : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ,
      Z.PosSemidef → (∀ l : Fin 2, (gapLmiH l * Z).trace + a l = 0) →
        (gapLmiH₀ * Z).trace = 1 := by
    intro Z hZ hZa
    have hZ00 : Z 0 0 = 0 := by
      have h0 := hZa 0
      simp only [gapLmiH, a, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero] at h0
      norm_num at h0
      linarith
    have hZsym : Z 2 0 = Z 0 2 := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hZ.isHermitian.eq 0) 2
    have hZ11 : Z 1 1 + 2 * Z 0 2 = 1 := by
      have h1 := hZa 1
      simp only [gapLmiH, a, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      norm_num at h1
      linarith
    have hZ02 : Z 0 2 = 0 := by
      by_contra hne
      let α : ℝ := -(Z 2 2 + 1) / (2 * Z 0 2)
      let x : Fin 3 → ℝ := ![α, 0, 1]
      have hq := hZ.dotProduct_mulVec_nonneg x
      have hval : star x ⬝ᵥ Z.mulVec x = 2 * α * Z 0 2 + Z 2 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, x,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, hZ00, hZsym]
        ring
      have hcancel : 2 * α * Z 0 2 = -(Z 2 2 + 1) := by dsimp [α]; field_simp
      linarith
    have htr : (gapLmiH₀ * Z).trace = Z 1 1 := by
      simp [gapLmiH₀, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  refine ⟨hH₀, hH, h0mem, hprimal, hdualFeas, hdualEq, ?_⟩
  rintro ⟨Z, hZ, hZa, hle⟩
  linarith [hdualEq Z hZ hZa]

end Witnesses

end Matrix
