module

public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import PaperLib.Analysis.Fourier.SpectralMeasure.HadamardTriple
import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Multi-Cube Exponential Riesz Bases and Phase-Matrix Singular Values

Multi-cube domains $T(p_1, \dots, p_N) = \bigcup_{k=1}^N (p_k + Q_d)$ in $\mathbb{R}^d$, their
associated $N \times N$ exponential phase matrices
$\Gamma = (e^{2\pi i \langle \delta_j, p_k \rangle})_{j,k}$, exact squared singular value bounds
for square complex matrices, and the sharp multi-cube exponential Riesz basis theorem characterizing
when $\bigcup_{j=1}^N \{e^{2\pi i \langle n + \delta_j, x \rangle}\}_{n \in \mathbb{Z}^d}$ is an
$(A, B)$-Riesz basis of $L^2(T)$ in terms of the extreme squared singular values of $\Gamma$.

## Main declarations

* `MeasureTheory.multiCube`, `MeasureTheory.multiCube_def`, `MeasureTheory.mem_multiCube_iff`,
  `MeasureTheory.measurableSet_multiCube`, `MeasureTheory.volume_multiCube_ne_top`,
  `MeasureTheory.pairwise_disjoint_vadd_centeredCube_of_injective`,
  `MeasureTheory.volume_multiCube_of_injective`
* `MeasureTheory.multiCubeIco`, `MeasureTheory.multiCubeIco_def`,
  `MeasureTheory.mem_multiCubeIco_iff`, `MeasureTheory.multiCubeIco_eq_vadd_multiCube`,
  `MeasureTheory.measurableSet_multiCubeIco`, `MeasureTheory.volume_multiCubeIco_ne_top`
* `MeasureTheory.expPhaseMatrix`, `MeasureTheory.expPhaseMatrix_def`,
  `MeasureTheory.expPhaseMatrix_apply`
* `Matrix.transpose_singularValues_eq`,
  `Matrix.norm_apply_sq_le_sq_maxSingularValue`, `Matrix.exists_unit_norm_apply_sq_eq_sq_min`,
  `Matrix.exists_unit_norm_apply_sq_eq_sq_max`, `Matrix.isUnit_det_iff_minSingularValue_pos`,
  `Matrix.det_ne_zero_iff_minSingularValue_pos`, `Matrix.le_sq_minSingularValue_of_forall_le`,
  `Matrix.sq_maxSingularValue_le_of_forall_le`
* `MeasureTheory.isRieszBasis_multiCube_iff_bounds`,
  `MeasureTheory.exists_isRieszBasis_multiCube_iff_det_ne_zero`,
  `MeasureTheory.isRieszBasis_multiCube_optimal`,
  `MeasureTheory.isRieszBasis_multiCubeIco_iff_bounds`,
  `MeasureTheory.isRieszBasis_multiCubeIco_of_norm_bounds`
* `MeasureTheory.exists_isRieszBasis_multiCube_finTwo`,
  `MeasureTheory.exists_not_isRieszBasis_multiCube_finTwo`
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace Pointwise ComplexConjugate Matrix

/-! ### 1. Exact squared singular value bounds for square complex matrices -/

namespace Matrix

section SingularValueBounds

variable {N : ℕ}

private lemma toEuclideanLin_map_star_apply_conj (M : Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    WithLp.toLp 2 (fun i : Fin N ↦ star ((Matrix.toEuclideanLin M v) i)) =
      Matrix.toEuclideanLin (M.map star) (WithLp.toLp 2 (fun i : Fin N ↦ star (v i))) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The transpose `Mᵀ` of a complex square matrix has the same singular values as `M`. -/
theorem transpose_singularValues_eq (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.toEuclideanLin Mᵀ).singularValues = (Matrix.toEuclideanLin M).singularValues := by
  let T := Matrix.toEuclideanLin M
  let Tt := Matrix.toEuclideanLin Mᵀ
  let Th := Matrix.toEuclideanLin Mᴴ
  have hTh : Th.singularValues = T.singularValues := by
    have hadj : Th = LinearMap.adjoint T := by
      simp [Th, T, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hadj, LinearMap.singularValues_adjoint]
  rw [← hTh]
  let b := Th.rightSingularBasis
  let e : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) → EuclideanSpace ℂ (Fin N) :=
    fun i ↦ WithLp.toLp 2 (fun k : Fin N ↦ star (b i k))
  have he_orth : Orthonormal ℂ e := orthonormal_iff_ite.mpr fun i j ↦ by
    have hinner : ⟪e i, e j⟫_ℂ = star ⟪b i, b j⟫_ℂ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, e, star_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs <;> simp
  let eb := OrthonormalBasis.mkOfOrthogonalEqBot he_orth <| by
    have hspan : Submodule.span ℂ (Set.range e) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
    rw [hspan, Submodule.top_orthogonal_eq_bot]
  have heigen : ∀ i, (LinearMap.adjoint Tt ∘ₗ Tt) (eb i) =
      ((Th.singularValues i ^ 2 : ℝ) : ℂ) • eb i := fun i ↦ by
    rw [show eb i = e i by simp [eb]]
    have hbi := Th.adjoint_comp_self_rightSingularBasis i
    have hmat : (Mᵀ)ᴴ * Mᵀ = ((Mᴴ)ᴴ * Mᴴ).map star := by
      ext j k; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hcomp : ∀ A : Matrix (Fin N) (Fin N) ℂ,
        LinearMap.adjoint (Matrix.toEuclideanLin A) ∘ₗ Matrix.toEuclideanLin A =
          Matrix.toEuclideanLin (Aᴴ * A) := fun A ↦ by
      simp [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
        Matrix.toLpLin_mul_same]
    rw [hcomp Mᵀ, hmat, ← toEuclideanLin_map_star_apply_conj]
    rw [hcomp Mᴴ] at hbi
    change WithLp.toLp 2 (fun k : Fin N ↦ star (((Matrix.toEuclideanLin ((Mᴴ)ᴴ * Mᴴ)) (b i)) k)) = _
    rw [show b i = Th.rightSingularBasis i from rfl, hbi]
    ext k; simp [e, b, Complex.conj_ofReal]
  ext k
  by_cases hk : k < Module.finrank ℂ (EuclideanSpace ℂ (Fin N))
  · exact (sq_eq_sq₀ (Tt.singularValues_nonneg k) (Th.singularValues_nonneg k)).mp <| by
      simpa using Tt.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis eb
        (fun _ _ hij ↦ Th.sq_singularValues_antitone hij) heigen ⟨k, hk⟩
  · rw [Tt.singularValues_of_finrank_le (not_lt.mp hk),
      Th.singularValues_of_finrank_le (not_lt.mp hk)]

/-- Every vector `v` satisfies `‖M v‖^2 ≤ σ_0(M)^2 * ‖v‖^2`. -/
theorem norm_apply_sq_le_sq_maxSingularValue (M : Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤
      (Matrix.toEuclideanLin M).singularValues 0 ^ 2 * ‖v‖ ^ 2 := by
  let T := Matrix.toEuclideanLin M
  have hv : v ∈ T.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} := by
    rw [T.rightSingularBasis.mem_spanIndices_iff]; exact fun _ hi ↦ absurd (Nat.zero_le _) hi
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (T.norm_apply_le_singularValues_mul_norm hv) 2

/-- The smallest singular value `σ_{N-1}(M)` is attained at a unit vector. -/
theorem exists_unit_norm_apply_sq_eq_sq_min (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ v : EuclideanSpace ℂ (Fin N), ‖v‖ = 1 ∧
      ‖Matrix.toEuclideanLin M v‖ ^ 2 = (Matrix.toEuclideanLin M).singularValues (N - 1) ^ 2 :=
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) :=
    ⟨N - 1, by rw [finrank_euclideanSpace_fin]; omega⟩
  ⟨(Matrix.toEuclideanLin M).rightSingularBasis i₀,
    (Matrix.toEuclideanLin M).rightSingularBasis.norm_eq_one i₀,
    by rw [(Matrix.toEuclideanLin M).norm_apply_rightSingularBasis i₀]⟩

/-- The largest singular value `σ_0(M)` is attained at a unit vector. -/
theorem exists_unit_norm_apply_sq_eq_sq_max (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ v : EuclideanSpace ℂ (Fin N), ‖v‖ = 1 ∧
      ‖Matrix.toEuclideanLin M v‖ ^ 2 = (Matrix.toEuclideanLin M).singularValues 0 ^ 2 :=
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) :=
    ⟨0, by rw [finrank_euclideanSpace_fin]; exact hN⟩
  ⟨(Matrix.toEuclideanLin M).rightSingularBasis i₀,
    (Matrix.toEuclideanLin M).rightSingularBasis.norm_eq_one i₀,
    by rw [(Matrix.toEuclideanLin M).norm_apply_rightSingularBasis i₀]⟩

/-- A square complex matrix `M` has unit determinant if and only if its smallest singular value
`σ_{N-1}(M)` is strictly positive. -/
theorem isUnit_det_iff_minSingularValue_pos (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ) :
    IsUnit M.det ↔ 0 < (Matrix.toEuclideanLin M).singularValues (N - 1) := by
  let T := Matrix.toEuclideanLin M
  have hinj_det : IsUnit M.det ↔ Function.Injective T := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    let e := WithLp.linearEquiv 2 ℂ (Fin N → ℂ)
    have hT : T = e.symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ e.toLinearMap := rfl
    exact ⟨fun h _ _ hxy ↦ e.injective (h <| by simpa [hT] using congrArg e hxy),
      fun h _ _ hxy ↦ e.symm.injective (h <| by simp [hT, hxy])⟩
  rw [hinj_det, T.injective_iff_forall_lt_finrank_singularValues_pos, finrank_euclideanSpace_fin]
  exact ⟨fun h ↦ h (N - 1) (by omega),
    fun hpos i hi ↦ hpos.trans_le (T.singularValues_antitone (by omega))⟩

/-- A square complex matrix `M` is nonsingular (`M.det ≠ 0`) if and only if its smallest singular
value `σ_{N-1}(M)` is strictly positive. -/
theorem det_ne_zero_iff_minSingularValue_pos (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ) :
    M.det ≠ 0 ↔ 0 < (Matrix.toEuclideanLin M).singularValues (N - 1) := by
  rw [← isUnit_iff_ne_zero, isUnit_det_iff_minSingularValue_pos hN M]

/-- Any uniform quadratic lower bound `a * ‖v‖^2 ≤ ‖M v‖^2` satisfies `a ≤ σ_{N-1}(M)^2`. -/
theorem le_sq_minSingularValue_of_forall_le (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℂ} {a : ℝ}
    (h : ∀ v : EuclideanSpace ℂ (Fin N), a * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M v‖ ^ 2) :
    a ≤ (Matrix.toEuclideanLin M).singularValues (N - 1) ^ 2 := by
  obtain ⟨v, hv, hMv⟩ := exists_unit_norm_apply_sq_eq_sq_min hN M; simpa [hv, hMv] using h v

/-- Any uniform quadratic upper bound `‖M v‖^2 ≤ b * ‖v‖^2` satisfies `σ_0(M)^2 ≤ b`. -/
theorem sq_maxSingularValue_le_of_forall_le (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℂ} {b : ℝ}
    (h : ∀ v : EuclideanSpace ℂ (Fin N), ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤ b * ‖v‖ ^ 2) :
    (Matrix.toEuclideanLin M).singularValues 0 ^ 2 ≤ b := by
  obtain ⟨v, hv, hMv⟩ := exists_unit_norm_apply_sq_eq_sq_max hN M; simpa [hv, hMv] using h v

end SingularValueBounds

end Matrix

/-! ### 2. Multi-cube domains and exponential phase matrix -/

namespace MeasureTheory

section MultiCubeDefs

/-- The multi-cube domain `⋃ k : Fin N, p k +ᵥ centeredCube d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def multiCube {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ k : Fin N, p k +ᵥ centeredCube d

/-- Unfolding lemma for `MeasureTheory.multiCube`. -/
lemma multiCube_def {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    multiCube p = ⋃ k : Fin N, p k +ᵥ centeredCube d := rfl

/-- Membership characterization for `MeasureTheory.multiCube`. -/
lemma mem_multiCube_iff {d N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ multiCube p ↔ ∃ k : Fin N, x ∈ p k +ᵥ centeredCube d := by
  simp [multiCube_def]

/-- Every multi-cube domain `multiCube p` is Borel measurable. -/
theorem measurableSet_multiCube {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (multiCube p) :=
  MeasurableSet.iUnion fun k ↦ (measurableSet_centeredCube d).const_vadd (p k)

/-- Every multi-cube domain `multiCube p` has finite Lebesgue measure. -/
theorem volume_multiCube_ne_top {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    volume (multiCube p) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) ?_
  calc volume (multiCube p)
      ≤ ∑ k : Fin N, volume (p k +ᵥ centeredCube d) := measure_iUnion_fintype_le _ _
    _ = (N : ℝ≥0∞) := by simp [measure_vadd, volume_centeredCube]

/-- Distinct integer lattice translates of `centeredCube d` are pairwise disjoint. -/
theorem pairwise_disjoint_vadd_centeredCube_of_injective {d N : ℕ} {p : Fin N → (Fin d → ℤ)}
    (hp : Function.Injective p) :
    Pairwise (Disjoint on fun k : Fin N ↦ zLatticeVec (p k) +ᵥ centeredCube d) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  have heq : y₂ + zLatticeVec (p k - p j) = y₁ := by
    change zLatticeVec (p k) + y₂ = zLatticeVec (p j) + y₁ at hxy
    rw [zLatticeVec_sub]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      congrArg (· - zLatticeVec (p j)) hxy
  have hq : centeredCubeQuotient (y₂ + zLatticeVec (p k - p j)) = 0 := by
    rw [heq]; exact centeredCubeQuotient_eq_zero_of_mem_centeredCube hy₁
  rw [centeredCubeQuotient_add_zLatticeVec,
    centeredCubeQuotient_eq_zero_of_mem_centeredCube hy₂, zero_add] at hq
  exact hjk (hp (sub_eq_zero.mp hq).symm)

/-- A multi-cube domain with injective integer centers has Lebesgue measure `N`. -/
theorem volume_multiCube_of_injective {d N : ℕ} {p : Fin N → (Fin d → ℤ)}
    (hp : Function.Injective p) :
    volume (multiCube (fun k ↦ zLatticeVec (p k))) = (N : ℝ≥0∞) := by
  rw [multiCube_def, measure_iUnion (pairwise_disjoint_vadd_centeredCube_of_injective hp)
    (fun _ ↦ (measurableSet_centeredCube d).const_vadd _), tsum_fintype]
  simp [measure_vadd, volume_centeredCube]

/-- The half-open multi-cube domain `⋃ k : Fin N, p k +ᵥ unitCubeIco d` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def multiCubeIco {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ k : Fin N, p k +ᵥ unitCubeIco d

/-- Unfolding lemma for `MeasureTheory.multiCubeIco`. -/
lemma multiCubeIco_def {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    multiCubeIco p = ⋃ k : Fin N, p k +ᵥ unitCubeIco d := rfl

/-- Membership characterization for `MeasureTheory.multiCubeIco`. -/
lemma mem_multiCubeIco_iff {d N : ℕ} {p : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ multiCubeIco p ↔ ∃ k : Fin N, x ∈ p k +ᵥ unitCubeIco d := by
  simp [multiCubeIco_def]

/-- `multiCubeIco p` is the translate of `multiCube p` by `(1/2, ..., 1/2)`. -/
theorem multiCubeIco_eq_vadd_multiCube {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    multiCubeIco p = (WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))) +ᵥ multiCube p := by
  ext x
  simp only [mem_multiCubeIco_iff, Set.mem_vadd_set_iff_neg_vadd_mem, mem_multiCube_iff,
    vadd_eq_add]
  refine exists_congr fun k ↦ ?_
  simp only [mem_unitCubeIco_iff, mem_centeredCube_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico]
  exact forall_congr' fun _ ↦
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every half-open multi-cube domain `multiCubeIco p` is Borel measurable. -/
theorem measurableSet_multiCubeIco {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (multiCubeIco p) := by
  rw [multiCubeIco_eq_vadd_multiCube]; exact (measurableSet_multiCube p).const_vadd _

/-- Every half-open multi-cube domain `multiCubeIco p` has finite Lebesgue measure. -/
theorem volume_multiCubeIco_ne_top {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    volume (multiCubeIco p) ≠ ⊤ := by
  rw [multiCubeIco_eq_vadd_multiCube, measure_vadd]; exact volume_multiCube_ne_top p

/-- The `N × N` exponential phase matrix `Γ_{j, k} = exp (2πi ⟪δ j, p k⟫)`. -/
@[expose] def expPhaseMatrix {d N : ℕ} (δ p : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ expBasisFun (δ j) (p k)

/-- Unfolding lemma for `MeasureTheory.expPhaseMatrix`. -/
lemma expPhaseMatrix_def {d N : ℕ} (δ p : Fin N → EuclideanSpace ℝ (Fin d)) :
    expPhaseMatrix δ p = Matrix.of fun j k ↦ expBasisFun (δ j) (p k) := rfl

/-- Entrywise evaluation of `MeasureTheory.expPhaseMatrix`. -/
@[simp, grind =] lemma expPhaseMatrix_apply {d N : ℕ} (δ p : Fin N → EuclideanSpace ℝ (Fin d))
    (j k : Fin N) :
    expPhaseMatrix δ p j k = expBasisFun (δ j) (p k) := rfl

end MultiCubeDefs

/-! ### 3. Multi-cube exponential Riesz basis theorem -/

section MultiCubeRieszBasis

private lemma expBasisFun_add_zLatticeVec_shift {d : ℕ} (n k : Fin d → ℤ)
    (δ y : EuclideanSpace ℝ (Fin d)) :
    expBasisFun (zLatticeVec n + δ) (y + zLatticeVec k) =
      expBasisFun δ (zLatticeVec k) * expBasisFun δ y * expBasisFun (zLatticeVec n) y := by
  have h1 : expBasisFun (zLatticeVec n) (zLatticeVec k) = 1 := by
    rw [expBasisFun_def, ← zLatticeVec_neg, expChar_zLatticeVec]
  rw [expBasisFun_add_left, expBasisFun_add_right, expBasisFun_add_right, h1, mul_one]; ring

private lemma integrableOn_centeredCube_of_continuous {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : Continuous f) : IntegrableOn f (centeredCube d) volume := by
  have hsub : centeredCube d ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) √(d : ℝ) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖y i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨h1, h2⟩ := (mem_centeredCube_iff.mp hy) i
          rw [Real.norm_eq_abs, sq_abs]; nlinarith
      _ = d := by simp
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 √(d : ℝ))).mono_set hsub

private lemma measurePreserving_add_zLatticeVec_centeredCube {d : ℕ} (k : Fin d → ℤ) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ zLatticeVec k + y)
      (volume.restrict (centeredCube d))
      (volume.restrict (zLatticeVec k +ᵥ centeredCube d)) :=
  (measurePreserving_add_left volume (zLatticeVec k)).restrict_image_emb
    (measurableEmbedding_addLeft (zLatticeVec k)) (centeredCube d)

private lemma integrableOn_shift_centeredCube {d N : ℕ} {p : Fin N → (Fin d → ℤ)}
    {E : Type*} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f (multiCube (fun k ↦ zLatticeVec (p k))) volume) (k : Fin N) :
    IntegrableOn (fun y ↦ f (y + zLatticeVec (p k))) (centeredCube d) volume :=
  (((measurePreserving_add_zLatticeVec_centeredCube (p k)).integrable_comp_emb
    (measurableEmbedding_addLeft (zLatticeVec (p k)))).mpr
    (hf.mono_set (Set.subset_iUnion (fun j ↦ zLatticeVec (p j) +ᵥ centeredCube d) k))).congr
    (ae_of_all _ fun y ↦ by change f (zLatticeVec (p k) + y) = _; rw [add_comm])

private lemma setIntegral_multiCube_eq_sum {d N : ℕ} {p : Fin N → (Fin d → ℤ)}
    (hp : Function.Injective p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f (multiCube (fun k ↦ zLatticeVec (p k))) volume) :
    ∫ x in multiCube (fun k ↦ zLatticeVec (p k)), f x =
      ∑ k : Fin N, ∫ y in centeredCube d, f (y + zLatticeVec (p k)) := by
  rw [multiCube_def, integral_iUnion_fintype
    (fun _ ↦ (measurableSet_centeredCube d).const_vadd _)
    (pairwise_disjoint_vadd_centeredCube_of_injective hp)
    (fun k ↦ hf.mono_set (Set.subset_iUnion (fun j ↦ zLatticeVec (p j) +ᵥ centeredCube d) k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (measurePreserving_add_zLatticeVec_centeredCube (p k)).integral_comp
    (measurableEmbedding_addLeft (zLatticeVec (p k))) f]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [add_comm])

private lemma norm_sq_eq_setIntegral_lp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℂ 2 (volume.restrict Ω)) :
    ‖f‖ ^ 2 = ∫ x in Ω, ‖f x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def]
  have hcast : (∫ x in Ω, ⟪f x, f x⟫_ℂ) = ((∫ x in Ω, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [show ∀ x, ⟪f x, f x⟫_ℂ = ((‖f x‖ ^ 2 : ℝ) : ℂ) from fun _ ↦ by simp]
    exact integral_ofReal
  rw [hcast]; simp

private lemma ae_eq_finset_sum_expBasisLp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume Ω ≠ ⊤) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (ξ : ι → EuclideanSpace ℝ (Fin d)) :
    ((∑ i ∈ s, c i • expBasisLp Ω hΩ (ξ i) : Lp ℂ 2 (volume.restrict Ω)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ i ∈ s, c i * expBasisFun (ξ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 (volume.restrict Ω)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • expBasisLp Ω hΩ (ξ a))
        (∑ i ∈ s, c i • expBasisLp Ω hΩ (ξ i)),
      Lp.coeFn_smul (c a) (expBasisLp Ω hΩ (ξ a)),
      coeFn_expBasisLp Ω hΩ (ξ a), ih] with x hadd hsmul hbasis hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hbasis, hih]

private lemma sum_prod_eq_sum_fiber {N d : ℕ} {M : Type*} [AddCommMonoid M]
    (s : Finset (Fin N × (Fin d → ℤ))) (f : Fin N × (Fin d → ℤ) → M) :
    ∑ jn ∈ s, f jn =
      ∑ j : Fin N, ∑ n ∈ (s.filter (fun x ↦ x.1 = j)).image Prod.snd, f (j, n) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun jn hjn ↦ ?_
    have hj : jn.1 = j := (Finset.mem_filter.mp hjn).2
    cases jn; dsimp only at hj ⊢; subst hj; rfl
  · intro a ha b hb hab
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab

private def multiCubeFiberVec {d N : ℕ}
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin N × (Fin d → ℤ))) (c : Fin N × (Fin d → ℤ) → ℂ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin N) := by
  classical
  exact WithLp.toLp 2 fun j ↦ expBasisFun (δ j) y *
    ∑ n ∈ (s.filter (fun x ↦ x.1 = j)).image Prod.snd, c (j, n) * expBasisFun (zLatticeVec n) y

private lemma continuous_multiCubeFiberVec {d N : ℕ}
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin N × (Fin d → ℤ))) (c : Fin N × (Fin d → ℤ) → ℂ) :
    Continuous (multiCubeFiberVec δ s c) := by
  classical
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).comp <| continuous_pi fun _ ↦ by fun_prop

private lemma norm_sum_multiCube_eq_integral_transpose {d N : ℕ}
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin N × (Fin d → ℤ))) (c : Fin N × (Fin d → ℤ) → ℂ) :
    let T := multiCube (fun k ↦ zLatticeVec (p k))
    let hT := volume_multiCube_ne_top (fun k ↦ zLatticeVec (p k))
    let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
    ‖∑ jn ∈ s, c jn • expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)‖ ^ 2 =
      ∫ y in centeredCube d, ‖Matrix.toEuclideanLin Γᵀ (multiCubeFiberVec δ s c y)‖ ^ 2 := by
  classical
  intro T hT Γ
  let g := multiCubeFiberVec δ s c
  let u : Lp ℂ 2 (volume.restrict T) :=
    ∑ jn ∈ s, c jn • expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)
  have hu_sq_ae : (fun x ↦ ‖u x‖ ^ 2) =ᵐ[volume.restrict T]
      fun x ↦ ‖∑ jn ∈ s, c jn * expBasisFun (zLatticeVec jn.2 + δ jn.1) x‖ ^ 2 :=
    (ae_eq_finset_sum_expBasisLp hT s c (fun jn ↦ zLatticeVec jn.2 + δ jn.1)).mono
      fun x hx ↦ by change ‖u x‖ ^ 2 = _; rw [show u x = _ from hx]
  have hu_int := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp
    (Lp.memLp u)).congr hu_sq_ae
  have hsplit : ∀ (k : Fin N) (y : EuclideanSpace ℝ (Fin d)),
      ∑ jn ∈ s, c jn * expBasisFun (zLatticeVec jn.2 + δ jn.1) (y + zLatticeVec (p k)) =
        (Matrix.toEuclideanLin Γᵀ (g y)) k := fun k y ↦ by
    rw [sum_prod_eq_sum_fiber s]
    change _ = ∑ j : Fin N, (Γᵀ k j) * (g y) j
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, expPhaseMatrix_apply, Γ, g, multiCubeFiberVec,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [expBasisFun_add_zLatticeVec_shift]; ring
  rw [show ‖∑ jn ∈ s, c jn • expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)‖ ^ 2 = ‖u‖ ^ 2 from rfl,
    norm_sq_eq_setIntegral_lp u, integral_congr_ae hu_sq_ae, setIntegral_multiCube_eq_sum hp hu_int]
  calc ∑ k : Fin N, ∫ y in centeredCube d,
          ‖∑ jn ∈ s, c jn * expBasisFun (zLatticeVec jn.2 + δ jn.1) (y + zLatticeVec (p k))‖ ^ 2
      = ∑ k : Fin N, ∫ y in centeredCube d, ‖(Matrix.toEuclideanLin Γᵀ (g y)) k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ integral_congr_ae
            (ae_of_all _ fun y ↦ by dsimp only; rw [hsplit k y])
    _ = ∫ y in centeredCube d, ∑ k : Fin N, ‖(Matrix.toEuclideanLin Γᵀ (g y)) k‖ ^ 2 :=
          (integral_finsetSum Finset.univ fun k _ ↦ integrableOn_centeredCube_of_continuous <|
            ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) k).comp <|
              (LinearMap.continuous_of_finiteDimensional _).comp
                (continuous_multiCubeFiberVec δ s c)).norm.pow 2).symm
    _ = ∫ y in centeredCube d, ‖Matrix.toEuclideanLin Γᵀ (g y)‖ ^ 2 :=
          integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [EuclideanSpace.norm_sq_eq])

private lemma integral_norm_g_sq_eq_sum {d N : ℕ}
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin N × (Fin d → ℤ))) (c : Fin N × (Fin d → ℤ) → ℂ) :
    (∫ y in centeredCube d, ‖multiCubeFiberVec δ s c y‖ ^ 2) = ∑ jn ∈ s, ‖c jn‖ ^ 2 := by
  classical
  let fiber : Fin N → Finset (Fin d → ℤ) := fun j ↦ (s.filter (fun x ↦ x.1 = j)).image Prod.snd
  let hQ : volume (centeredCube d) ≠ ⊤ := by simp
  have hnorm_j : ∀ j : Fin N,
      (∫ y in centeredCube d, ‖∑ n ∈ fiber j, c (j, n) * expBasisFun (zLatticeVec n) y‖ ^ 2) =
        ∑ n ∈ fiber j, ‖c (j, n)‖ ^ 2 := fun j ↦ by
    let w : Lp ℂ 2 (volume.restrict (centeredCube d)) :=
      ∑ n ∈ fiber j, c (j, n) • expBasisLp (centeredCube d) hQ (zLatticeVec n)
    have hw_int : (∫ y in centeredCube d,
        ‖∑ n ∈ fiber j, c (j, n) * expBasisFun (zLatticeVec n) y‖ ^ 2) = ‖w‖ ^ 2 := by
      rw [norm_sq_eq_setIntegral_lp w]
      exact integral_congr_ae ((ae_eq_finset_sum_expBasisLp hQ (fiber j) (fun n ↦ c (j, n))
        zLatticeVec).mono fun y hy ↦ by change _ = ‖w y‖ ^ 2; rw [show w y = _ from hy])
    rw [hw_int]
    have horth := (orthonormal_expBasisLp_centeredCube d).isRieszSequence
    linarith [horth.le_norm_sum_sq (fiber j) (fun n ↦ c (j, n)),
      horth.norm_sum_sq_le (fiber j) (fun n ↦ c (j, n))]
  calc ∫ y in centeredCube d, ‖multiCubeFiberVec δ s c y‖ ^ 2
      = ∫ y in centeredCube d,
          ∑ j : Fin N, ‖∑ n ∈ fiber j, c (j, n) * expBasisFun (zLatticeVec n) y‖ ^ 2 :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp [multiCubeFiberVec, fiber, norm_expBasisFun])
    _ = ∑ j : Fin N, ∫ y in centeredCube d,
          ‖∑ n ∈ fiber j, c (j, n) * expBasisFun (zLatticeVec n) y‖ ^ 2 :=
        integral_finsetSum Finset.univ fun j _ ↦
          integrableOn_centeredCube_of_continuous (by fun_prop)
    _ = ∑ j : Fin N, ∑ n ∈ fiber j, ‖c (j, n)‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ hnorm_j j
    _ = ∑ jn ∈ s, ‖c jn‖ ^ 2 := (sum_prod_eq_sum_fiber s (fun jn ↦ ‖c jn‖ ^ 2)).symm

private lemma multiCube_riesz_bounds {d N : ℕ}
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin N × (Fin d → ℤ))) (c : Fin N × (Fin d → ℤ) → ℂ) :
    let T := multiCube (fun k ↦ zLatticeVec (p k))
    let hT := volume_multiCube_ne_top (fun k ↦ zLatticeVec (p k))
    let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
    (Matrix.toEuclideanLin Γ).singularValues (N - 1) ^ 2 * (∑ jn ∈ s, ‖c jn‖ ^ 2) ≤
        ‖∑ jn ∈ s, c jn • expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)‖ ^ 2 ∧
      ‖∑ jn ∈ s, c jn • expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)‖ ^ 2 ≤
        (Matrix.toEuclideanLin Γ).singularValues 0 ^ 2 * (∑ jn ∈ s, ‖c jn‖ ^ 2) := by
  intro T hT Γ
  have htr := Matrix.transpose_singularValues_eq Γ
  have hg_int := integrableOn_centeredCube_of_continuous
    ((continuous_multiCubeFiberVec δ s c).norm.pow 2)
  have hMg_int := integrableOn_centeredCube_of_continuous
    (((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin Γᵀ)).comp
      (continuous_multiCubeFiberVec δ s c)).norm.pow 2)
  rw [norm_sum_multiCube_eq_integral_transpose hp δ s c, ← integral_norm_g_sq_eq_sum δ s c,
    ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hg_int.const_mul _) hMg_int fun _ ↦ by
      rw [← htr]; simpa [Matrix.minSingularValue_def] using Γᵀ.sq_minSingularValue_mul_norm_sq_le _,
    integral_mono hMg_int (hg_int.const_mul _) fun _ ↦ by
      rw [← htr]; exact Matrix.norm_apply_sq_le_sq_maxSingularValue Γᵀ _⟩

private lemma dense_span_multiCube_of_det_ne_zero {d N : ℕ}
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (hdet : (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))).det ≠ 0) :
    let T := multiCube (fun k ↦ zLatticeVec (p k))
    let hT := volume_multiCube_ne_top (fun k ↦ zLatticeVec (p k))
    Dense (Submodule.span ℂ
      (Set.range fun jn : Fin N × (Fin d → ℤ) ↦
        expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)) :
      Set (Lp ℂ 2 (volume.restrict T))) := by
  intro T hT
  let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
  let v : Fin N × (Fin d → ℤ) → Lp ℂ 2 (volume.restrict T) :=
    fun jn ↦ expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)
  set V : Submodule ℂ (Lp ℂ 2 (volume.restrict T)) :=
    (Submodule.span ℂ (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have horth : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro F hFV
    have hF_orth : ∀ jn, ⟪v jn, F⟫_ℂ = 0 := fun jn ↦
      (Submodule.mem_orthogonal V F).mp hFV (v jn)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨jn, rfl⟩))
    have hF_mem : ∀ k : Fin N,
        MemLp (fun y ↦ (F : EuclideanSpace ℝ (Fin d) → ℂ) (y + zLatticeVec (p k))) 2
          (volume.restrict (centeredCube d)) := fun k ↦
      (((Lp.memLp F).mono_measure (Measure.restrict_mono (Set.subset_iUnion
        (fun j ↦ zLatticeVec (p j) +ᵥ centeredCube d) k) le_rfl)).comp_measurePreserving
        (measurePreserving_add_zLatticeVec_centeredCube (p k))).ae_eq
        (ae_of_all _ fun y ↦ by simp [add_comm])
    let hQ : volume (centeredCube d) ≠ ⊤ := by simp
    have hsum_ae_zero : ∀ j : Fin N,
        (fun y ↦ ∑ k : Fin N, star (Γ j k) * F (y + zLatticeVec (p k))) =ᵐ[
          volume.restrict (centeredCube d)] 0 := fun j ↦ by
      let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
        star (expBasisFun (δ j) y) * ∑ k : Fin N, star (Γ j k) * F (y + zLatticeVec (p k))
      have hsum_mem : MemLp (fun y ↦ ∑ k : Fin N, star (Γ j k) * F (y + zLatticeVec (p k))) 2
          (volume.restrict (centeredCube d)) :=
        memLp_finsetSum Finset.univ fun k _ ↦ (hF_mem k).const_mul (star (Γ j k))
      have hφ_mem : MemLp φ 2 (volume.restrict (centeredCube d)) :=
        hsum_mem.mono (((continuous_expBasisFun (δ j)).star.aestronglyMeasurable).mul
          hsum_mem.aestronglyMeasurable) (ae_of_all _ fun _ ↦ by
            simp only [φ, norm_mul, norm_star, norm_expBasisFun, one_mul]; rfl)
      let φLp : Lp ℂ 2 (volume.restrict (centeredCube d)) := hφ_mem.toLp φ
      have hφ_orth : ∀ n : Fin d → ℤ, ⟪centeredCubeExpHilbertBasis d n, φLp⟫_ℂ = 0 := fun n ↦ by
        rw [centeredCubeExpHilbertBasis_apply, L2.inner_def, ← hF_orth (j, n), L2.inner_def]
        have hae_vF : (fun x ↦ ⟪(v (j, n)) x, F x⟫_ℂ) =ᵐ[volume.restrict T]
            fun x ↦ star (expBasisFun (zLatticeVec n + δ j) x) * F x :=
          (coeFn_expBasisLp T hT (zLatticeVec n + δ j)).mono fun x hx ↦ by
            change ⟪(v (j, n)) x, F x⟫_ℂ = _
            rw [show (v (j, n)) x = _ from hx, RCLike.inner_apply, mul_comm, Complex.star_def]
        have hint_vF := (L2.integrable_inner (𝕜 := ℂ) (v (j, n)) F).congr hae_vF
        rw [integral_congr_ae hae_vF, setIntegral_multiCube_eq_sum hp hint_vF,
          ← integral_finsetSum Finset.univ fun k _ ↦ integrableOn_shift_centeredCube hint_vF k]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_expBasisLp (centeredCube d) hQ (zLatticeVec n),
          MemLp.coeFn_toLp hφ_mem] with y hyn hφy
        rw [hyn, show φLp y = φ y from hφy, RCLike.inner_apply, ← Complex.star_def]
        simp only [φ, expBasisFun_add_zLatticeVec_shift, expPhaseMatrix_apply, Γ,
          star_mul', Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hφ_zero : φLp = 0 := (centeredCubeExpHilbertBasis d).repr.injective <| by
        ext n; rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, hφ_orth n]
      have hφ_ae : φ =ᵐ[volume.restrict (centeredCube d)] 0 := by
        have h1 : (φLp : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (centeredCube d)] φ :=
          MemLp.coeFn_toLp hφ_mem
        rw [hφ_zero] at h1
        exact h1.symm.trans (Lp.coeFn_zero ℂ 2 (volume.restrict (centeredCube d)))
      filter_upwards [hφ_ae] with y hy
      simp only [φ, Pi.zero_apply, mul_eq_zero] at hy ⊢
      exact hy.resolve_left (star_ne_zero.mpr (expBasisFun_ne_zero _ _))
    have hdet_conj : (Γ.map star).det ≠ 0 := by
      rw [← Matrix.det_transpose (Γ.map star),
        show (Γ.map star)ᵀ = Γᴴ by
          ext j k; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply],
        Matrix.det_conjTranspose]
      exact star_ne_zero.mpr hdet
    have hFk_zero : ∀ k : Fin N,
        (fun y ↦ F (y + zLatticeVec (p k))) =ᵐ[volume.restrict (centeredCube d)] 0 := fun k ↦ by
      filter_upwards [ae_all_iff.mpr hsum_ae_zero] with y hy
      have hmul : (Γ.map star).mulVec (fun i ↦ F (y + zLatticeVec (p i))) =
          (Γ.map star).mulVec 0 := by
        ext j; simpa [Matrix.mulVec, dotProduct] using hy j
      exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_conj)) hmul) k
    have hF_norm_zero : ‖F‖ ^ 2 = 0 := by
      rw [norm_sq_eq_setIntegral_lp F, setIntegral_multiCube_eq_sum hp
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_congr_ae ((hFk_zero k).mono fun y hy ↦ by
        change ‖F (y + zLatticeVec (p k))‖ ^ 2 = (0 : ℝ)
        rw [show F (y + zLatticeVec (p k)) = 0 from hy]; simp), integral_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hF_norm_zero)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  change V = ⊤
  rw [← V.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]

private lemma setIntegral_centeredCube_norm_sq_sub_le {d N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)} (u : EuclideanSpace ℂ (Fin N))
    (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    |(∫ y in centeredCube d, ‖f y‖ ^ 2) - ‖u‖ ^ 2| ≤
      (1 + t⁻¹) * (∫ y in centeredCube d, ‖f y - u‖ ^ 2) + t * ‖u‖ ^ 2 := by
  have hconst : ∀ r : ℝ, ∫ _y in centeredCube d, r = r := fun r ↦ by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_centeredCube,
      ENNReal.toReal_one, one_mul]
  have hf_int : IntegrableOn (fun y ↦ ‖f y‖ ^ 2) (centeredCube d) volume :=
    integrableOn_centeredCube_of_continuous (hf.norm.pow 2)
  have hdiff_int : IntegrableOn (fun y ↦ ‖f y - u‖ ^ 2) (centeredCube d) volume :=
    integrableOn_centeredCube_of_continuous ((hf.sub continuous_const).norm.pow 2)
  have hpt : ∀ y, |‖f y‖ ^ 2 - ‖u‖ ^ 2| ≤ (1 + t⁻¹) * ‖f y - u‖ ^ 2 + t * ‖u‖ ^ 2 := fun y ↦ by
    have h1 := abs_norm_sub_norm_le (f y) u
    have h2 : ‖f y‖ + ‖u‖ ≤ ‖f y - u‖ + 2 * ‖u‖ := by linarith [norm_le_norm_sub_add (f y) u]
    have hmul : |‖f y‖ ^ 2 - ‖u‖ ^ 2| ≤ ‖f y - u‖ ^ 2 + 2 * ‖u‖ * ‖f y - u‖ := by
      rw [show ‖f y‖ ^ 2 - ‖u‖ ^ 2 = (‖f y‖ - ‖u‖) * (‖f y‖ + ‖u‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have := mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      nlinarith
    have hamgm : 2 * ‖u‖ * ‖f y - u‖ ≤ t * ‖u‖ ^ 2 + t⁻¹ * ‖f y - u‖ ^ 2 :=
      le_of_mul_le_mul_left (by
        have : t * (t * ‖u‖ ^ 2 + t⁻¹ * ‖f y - u‖ ^ 2) = t ^ 2 * ‖u‖ ^ 2 + ‖f y - u‖ ^ 2 := by
          field_simp [ht.ne']
        rw [this]; nlinarith [sq_nonneg (t * ‖u‖ - ‖f y - u‖)]) ht
    linarith
  calc |(∫ y in centeredCube d, ‖f y‖ ^ 2) - ‖u‖ ^ 2|
      = |∫ y in centeredCube d, (‖f y‖ ^ 2 - ‖u‖ ^ 2)| := by
          rw [integral_sub hf_int (integrable_const _), hconst]
    _ ≤ ∫ y in centeredCube d, |‖f y‖ ^ 2 - ‖u‖ ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ y in centeredCube d, ((1 + t⁻¹) * ‖f y - u‖ ^ 2 + t * ‖u‖ ^ 2) :=
          integral_mono (hf_int.sub (integrable_const _)).abs
            ((hdiff_int.const_mul _).add (integrable_const _)) hpt
    _ = (1 + t⁻¹) * (∫ y in centeredCube d, ‖f y - u‖ ^ 2) + t * ‖u‖ ^ 2 := by
          rw [integral_add (hdiff_int.const_mul _) (integrable_const _), integral_const_mul, hconst]

private lemma exists_multiCube_approx_unit_vector {d N : ℕ}
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℂ (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    let T := multiCube (fun k ↦ zLatticeVec (p k))
    let hT := volume_multiCube_ne_top (fun k ↦ zLatticeVec (p k))
    let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
    ∃ (s : Finset (Fin N × (Fin d → ℤ))) (c : Fin N × (Fin d → ℤ) → ℂ),
      |∑ jn ∈ s, ‖c jn‖ ^ 2 - ‖u‖ ^ 2| < ε ∧
        |‖∑ jn ∈ s, c jn • expBasisLp T hT (zLatticeVec jn.2 + δ jn.1)‖ ^ 2 -
          ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2| < ε := by
  classical
  intro T hT Γ
  let hQ : volume (centeredCube d) ≠ ⊤ := by simp
  let target : Fin N → Lp ℂ 2 (volume.restrict (centeredCube d)) :=
    fun j ↦ u j • expBasisLp (centeredCube d) hQ (-δ j)
  let σ0 : ℝ := (Matrix.toEuclideanLin Γᵀ).singularValues 0
  let t0 : ℝ := ε / (2 * (‖u‖ ^ 2 + ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 + 1))
  have ht0_pos : 0 < t0 := by positivity
  let C0 : ℝ := (1 + t0⁻¹) * (σ0 ^ 2 + 1) * ((N : ℝ) + 1)
  have hC0_pos : 0 < C0 := by positivity
  let η : ℝ := √(ε / (2 * C0))
  have hη_sq : η ^ 2 = ε / (2 * C0) := Real.sq_sqrt (by positivity)
  have happrox : ∀ j : Fin N, ∃ (t : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ),
      ‖(∑ n ∈ t, a n • expBasisLp (centeredCube d) hQ (zLatticeVec n)) - target j‖ < η := fun j ↦ by
    have hdense :=
      (InnerProductSpace.isRieszBasis_iff.mp (isRieszBasis_expBasisLp_centeredCube d)).2
    obtain ⟨w, hw_dist, hw_span⟩ := Metric.dense_iff.mp hdense (target j) η
      (Real.sqrt_pos.mpr (by positivity))
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hw_span
    obtain ⟨a, ha⟩ := hw_span
    rw [Metric.mem_ball, dist_eq_norm] at hw_dist
    exact ⟨a.support, a, by rwa [show ∑ n ∈ a.support,
      a n • expBasisLp (centeredCube d) hQ (zLatticeVec n) = w from ha]⟩
  choose t a hta using happrox
  let s : Finset (Fin N × (Fin d → ℤ)) :=
    Finset.univ.biUnion fun j : Fin N ↦ (t j).image (fun n ↦ (j, n))
  let c : Fin N × (Fin d → ℤ) → ℂ := fun jn ↦ if jn.2 ∈ t jn.1 then a jn.1 jn.2 else 0
  have hfiber : ∀ j : Fin N, (s.filter (fun x ↦ x.1 = j)).image Prod.snd = t j := fun j ↦ by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Prod.exists, s]
    refine ⟨?_, fun hn ↦ ⟨j, n, ⟨⟨j, n, hn, rfl⟩, rfl⟩, rfl⟩⟩
    rintro ⟨j', n', ⟨⟨j'', n'', hn'', hpair⟩, rfl⟩, rfl⟩
    injection hpair with hj hn; subst hj; subst hn; exact hn''
  let g := multiCubeFiberVec δ s c
  have hg_coord : ∀ y j,
      g y j = expBasisFun (δ j) y * ∑ n ∈ t j, a j n * expBasisFun (zLatticeVec n) y := fun y j ↦ by
    simp only [g, multiCubeFiberVec, hfiber j]
    exact congrArg _ (Finset.sum_congr rfl fun n hn ↦ by simp [c, hn])
  let fjLp : Fin N → Lp ℂ 2 (volume.restrict (centeredCube d)) :=
    fun j ↦ ∑ n ∈ t j, a j n • expBasisLp (centeredCube d) hQ (zLatticeVec n)
  have hdiff_j : ∀ j : Fin N, (∫ y in centeredCube d, ‖g y j - u j‖ ^ 2) < η ^ 2 := fun j ↦ by
    have hae_sub : (fun y ↦ ‖g y j - u j‖ ^ 2) =ᵐ[volume.restrict (centeredCube d)]
        fun y ↦ ‖(fjLp j - target j : Lp ℂ 2 (volume.restrict (centeredCube d))) y‖ ^ 2 := by
      filter_upwards [ae_eq_finset_sum_expBasisLp hQ (t j) (a j) zLatticeVec,
        Lp.coeFn_smul (u j) (expBasisLp (centeredCube d) hQ (-δ j)),
        coeFn_expBasisLp (centeredCube d) hQ (-δ j), Lp.coeFn_sub (fjLp j) (target j)]
        with y h1 h2 h3 h4
      have htgt : (target j) y = u j * expBasisFun (-δ j) y := by simp [target, h2, h3]
      rw [h4, Pi.sub_apply, show (fjLp j) y = _ from h1, htgt, hg_coord y j]
      have hmul : expBasisFun (δ j) y * (∑ n ∈ t j, a j n * expBasisFun (zLatticeVec n) y) - u j =
          expBasisFun (δ j) y * ((∑ n ∈ t j, a j n * expBasisFun (zLatticeVec n) y) -
            u j * expBasisFun (-δ j) y) := by
        rw [mul_sub]; congr 1
        rw [← mul_assoc, mul_comm (expBasisFun (δ j) y) (u j), mul_assoc,
          ← expBasisFun_add_left, add_neg_cancel, expBasisFun_zero_left, mul_one]
      rw [hmul, norm_mul, norm_expBasisFun, one_mul]
    rw [integral_congr_ae hae_sub, ← norm_sq_eq_setIntegral_lp]
    exact pow_lt_pow_left₀ (hta j) (norm_nonneg _) two_ne_zero
  have hdiff_g : (∫ y in centeredCube d, ‖g y - u‖ ^ 2) ≤ (N : ℝ) * η ^ 2 := by
    have hint_j : ∀ j : Fin N, IntegrableOn (fun y ↦ ‖g y j - u j‖ ^ 2) (centeredCube d) volume :=
      fun j ↦ integrableOn_centeredCube_of_continuous <|
        (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) j).comp
          (continuous_multiCubeFiberVec δ s c)).sub continuous_const).norm.pow 2
    rw [show (fun y ↦ ‖g y - u‖ ^ 2) = fun y ↦ ∑ j : Fin N, ‖g y j - u j‖ ^ 2 by
        funext y; rw [EuclideanSpace.norm_sq_eq]; rfl,
      integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    calc ∑ j : Fin N, ∫ y in centeredCube d, ‖g y j - u j‖ ^ 2
        ≤ ∑ _j : Fin N, η ^ 2 := Finset.sum_le_sum fun j _ ↦ (hdiff_j j).le
      _ = (N : ℝ) * η ^ 2 := by simp
  have hclose : ∀ {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
      {v : EuclideanSpace ℂ (Fin N)} {M : ℝ}, Continuous f →
      (∫ y in centeredCube d, ‖f y - v‖ ^ 2) ≤ M * η ^ 2 → (1 + t0⁻¹) * M ≤ C0 →
      ‖v‖ ^ 2 < ‖u‖ ^ 2 + ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 + 1 →
      |(∫ y in centeredCube d, ‖f y‖ ^ 2) - ‖v‖ ^ 2| < ε := fun {f v M} hf hM hMC hv ↦ by
    have h1 := setIntegral_centeredCube_norm_sq_sub_le v hf ht0_pos
    have hC0_η : C0 * η ^ 2 = ε / 2 := by rw [hη_sq]; field_simp [hC0_pos.ne']
    have hden : 0 < ‖u‖ ^ 2 + ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 + 1 := by positivity
    have htv : t0 * ‖v‖ ^ 2 < ε / 2 := by
      calc t0 * ‖v‖ ^ 2
          = (ε / 2) * (‖v‖ ^ 2 / (‖u‖ ^ 2 + ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 + 1)) := by
            simp only [t0]; field_simp [hden.ne']
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr hv) (by positivity)
        _ = ε / 2 := mul_one _
    have h3 : (1 + t0⁻¹) * (∫ y in centeredCube d, ‖f y - v‖ ^ 2) ≤ C0 * η ^ 2 :=
      (mul_le_mul_of_nonneg_left hM (by positivity)).trans (by nlinarith [sq_nonneg η])
    linarith
  refine ⟨s, c, ?_, ?_⟩
  · rw [← integral_norm_g_sq_eq_sum δ s c]
    exact hclose (continuous_multiCubeFiberVec δ s c) hdiff_g
      (by simp only [C0]; nlinarith [sq_nonneg σ0, show 0 ≤ 1 + t0⁻¹ by positivity])
      (by linarith [sq_nonneg ‖Matrix.toEuclideanLin Γᵀ u‖])
  · rw [norm_sum_multiCube_eq_integral_transpose hp δ s c]
    have hcont_Mg : Continuous fun y ↦ Matrix.toEuclideanLin Γᵀ (g y) :=
      (LinearMap.continuous_of_finiteDimensional _).comp (continuous_multiCubeFiberVec δ s c)
    have hdiff_Mg_le :
        (∫ y in centeredCube d, ‖Matrix.toEuclideanLin Γᵀ (g y) - Matrix.toEuclideanLin Γᵀ u‖ ^ 2) ≤
          (σ0 ^ 2 * (N : ℝ)) * η ^ 2 := by
      have h1 : IntegrableOn
          (fun y ↦ ‖Matrix.toEuclideanLin Γᵀ (g y) - Matrix.toEuclideanLin Γᵀ u‖ ^ 2)
          (centeredCube d) volume :=
        integrableOn_centeredCube_of_continuous ((hcont_Mg.sub continuous_const).norm.pow 2)
      have h2 : IntegrableOn (fun y ↦ ‖g y - u‖ ^ 2) (centeredCube d) volume :=
        integrableOn_centeredCube_of_continuous
          (((continuous_multiCubeFiberVec δ s c).sub continuous_const).norm.pow 2)
      have hle_int := integral_mono h1 (h2.const_mul (σ0 ^ 2)) fun y ↦ by
        dsimp only; rw [← map_sub]; exact Matrix.norm_apply_sq_le_sq_maxSingularValue Γᵀ (g y - u)
      rw [integral_const_mul] at hle_int
      exact hle_int.trans <| by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff_g (sq_nonneg _)
    exact hclose hcont_Mg hdiff_Mg_le
      (by
        simp only [C0]
        have : 0 ≤ (1 + t0⁻¹) * σ0 ^ 2 := by positivity
        nlinarith [sq_nonneg σ0, show 0 ≤ 1 + t0⁻¹ by positivity])
      (by linarith [sq_nonneg ‖u‖])

private lemma quadratic_bounds_of_isRieszSequence_multiCube {d N : ℕ}
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d)) {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ
      (fun jn : Fin N × (Fin d → ℤ) ↦
        expBasisLp (multiCube (fun k ↦ zLatticeVec (p k)))
          (volume_multiCube_ne_top _) (zLatticeVec jn.2 + δ jn.1)) A B)
    (u : EuclideanSpace ℂ (Fin N)) :
    let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
    A * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
  intro Γ
  have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
  have hB : 0 < B := hA.trans_le (InnerProductSpace.isRieszSequence_iff.mp hr).2.1
  have hstep : ∀ {r d0 : ℝ}, 0 < r → 0 < d0 → d0 / (r + 2) * (r + 1) < d0 := fun {r d0} hr' hd ↦ by
    have hpos : 0 < r + 2 := by linarith
    calc d0 / (r + 2) * (r + 1) < d0 / (r + 2) * (r + 2) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hd hpos)
      _ = d0 := div_mul_cancel₀ d0 hpos.ne'
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hδ0 : 0 < A * ‖u‖ ^ 2 - ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 := sub_pos.mpr hlt
    obtain ⟨s, c, hc, hv⟩ :=
      exists_multiCube_approx_unit_vector hp δ u (div_pos hδ0 (by linarith : 0 < A + 2))
    have h1 := hr.le_norm_sum_sq s c; rw [abs_lt] at hc hv; nlinarith [hstep hA hδ0]
  · by_contra hlt; push Not at hlt
    have hδ0 : 0 < ‖Matrix.toEuclideanLin Γᵀ u‖ ^ 2 - B * ‖u‖ ^ 2 := sub_pos.mpr hlt
    obtain ⟨s, c, hc, hv⟩ :=
      exists_multiCube_approx_unit_vector hp δ u (div_pos hδ0 (by linarith : 0 < B + 2))
    have h1 := hr.norm_sum_sq_le s c; rw [abs_lt] at hc hv; nlinarith [hstep hB hδ0]

/-- **Multi-cube Exponential Riesz Basis Theorem (exact bounds)**: for `N > 0` distinct integer
centers `p : Fin N → (Fin d → ℤ)` and frequency shifts `δ : Fin N → EuclideanSpace ℝ (Fin d)`,
the exponential family `{e^{2πi ⟪n + δ j, x⟫}}` is an `(A, B)`-Riesz basis of
`L²(multiCube (zLatticeVec ∘ p))` if and only if `0 < A`, `A ≤ σ_{N-1}(Γ)^2`, and
`σ_0(Γ)^2 ≤ B`, where `Γ = expPhaseMatrix δ (zLatticeVec ∘ p)`. -/
theorem isRieszBasis_multiCube_iff_bounds {d N : ℕ} (hN : 0 < N)
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ
        (fun jn : Fin N × (Fin d → ℤ) ↦
          expBasisLp (multiCube (fun k ↦ zLatticeVec (p k)))
            (volume_multiCube_ne_top _) (zLatticeVec jn.2 + δ jn.1)) A B ↔
      0 < A ∧
        A ≤ (Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues
          (N - 1) ^ 2 ∧
        (Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues
          0 ^ 2 ≤ B := by
  let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
  constructor
  · intro hb
    have hr := (InnerProductSpace.isRieszBasis_iff.mp hb).1
    have hq := quadratic_bounds_of_isRieszSequence_multiCube hp δ hr
    have hmin := Matrix.le_sq_minSingularValue_of_forall_le hN (fun u ↦ (hq u).1)
    have hmax := Matrix.sq_maxSingularValue_le_of_forall_le hN (fun u ↦ (hq u).2)
    rw [Matrix.transpose_singularValues_eq Γ] at hmin hmax
    exact ⟨(InnerProductSpace.isRieszSequence_iff.mp hr).1, hmin, hmax⟩
  · rintro ⟨hA, hmin, hmax⟩
    have hAB : A ≤ B := (hmin.trans
      ((Matrix.toEuclideanLin Γ).sq_singularValues_antitone (Nat.zero_le _))).trans hmax
    have hdet : Γ.det ≠ 0 := (Matrix.det_ne_zero_iff_minSingularValue_pos hN Γ).mpr <| by
      have := (Matrix.toEuclideanLin Γ).singularValues_nonneg (N - 1); nlinarith
    refine InnerProductSpace.isRieszBasis_iff.mpr
      ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s c ↦ ?_⟩,
        dense_span_multiCube_of_det_ne_zero hp δ hdet⟩
    obtain ⟨hlow, hupp⟩ := multiCube_riesz_bounds hp δ s c
    have hsum_nn : 0 ≤ ∑ jn ∈ s, ‖c jn‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right hmin hsum_nn).trans hlow,
      hupp.trans (mul_le_mul_of_nonneg_right hmax hsum_nn)⟩

/-- **Multi-cube Exponential Riesz Basis Theorem (nonsingularity criterion)**: the exponential
family `{e^{2πi ⟪n + δ j, x⟫}}` forms a Riesz basis of `L²(multiCube (zLatticeVec ∘ p))` for some
bounds `(A, B)` if and only if the phase matrix `expPhaseMatrix δ (zLatticeVec ∘ p)` is
nonsingular. -/
theorem exists_isRieszBasis_multiCube_iff_det_ne_zero {d N : ℕ} (hN : 0 < N)
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ
        (fun jn : Fin N × (Fin d → ℤ) ↦
          expBasisLp (multiCube (fun k ↦ zLatticeVec (p k)))
            (volume_multiCube_ne_top _) (zLatticeVec jn.2 + δ jn.1)) A B) ↔
      (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))).det ≠ 0 := by
  let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
  constructor
  · rintro ⟨A, B, hb⟩
    obtain ⟨hA, hmin, _⟩ := (isRieszBasis_multiCube_iff_bounds hN hp δ A B).mp hb
    have hnn := (Matrix.toEuclideanLin Γ).singularValues_nonneg (N - 1)
    exact (Matrix.det_ne_zero_iff_minSingularValue_pos hN Γ).mpr (by nlinarith)
  · intro hdet
    have hσ := (Matrix.det_ne_zero_iff_minSingularValue_pos hN Γ).mp hdet
    exact ⟨(Matrix.toEuclideanLin Γ).singularValues (N - 1) ^ 2,
      (Matrix.toEuclideanLin Γ).singularValues 0 ^ 2,
      (isRieszBasis_multiCube_iff_bounds hN hp δ _ _).mpr ⟨sq_pos_of_pos hσ, le_rfl, le_rfl⟩⟩

/-- When the phase matrix `Γ = expPhaseMatrix δ (zLatticeVec ∘ p)` is nonsingular, the multi-cube
exponential family is a Riesz basis with the optimal squared singular value bounds
`(σ_{N-1}(Γ)^2, σ_0(Γ)^2)`. -/
theorem isRieszBasis_multiCube_optimal {d N : ℕ} (hN : 0 < N)
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d))
    (hdet : (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))).det ≠ 0) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun jn : Fin N × (Fin d → ℤ) ↦
        expBasisLp (multiCube (fun k ↦ zLatticeVec (p k)))
          (volume_multiCube_ne_top _) (zLatticeVec jn.2 + δ jn.1))
      ((Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues
        (N - 1) ^ 2)
      ((Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues
        0 ^ 2) :=
  (isRieszBasis_multiCube_iff_bounds hN hp δ _ _).mpr
    ⟨sq_pos_of_pos ((Matrix.det_ne_zero_iff_minSingularValue_pos hN _).mp hdet), le_rfl, le_rfl⟩

/-- **Half-open multi-cube Exponential Riesz Basis Theorem (exact bounds)**: exact characterization
of `(A, B)`-Riesz bases on `multiCubeIco (zLatticeVec ∘ p)` in terms of the extreme squared
singular values of `expPhaseMatrix δ (zLatticeVec ∘ p)`. -/
theorem isRieszBasis_multiCubeIco_iff_bounds {d N : ℕ} (hN : 0 < N)
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d)) (A B : ℝ) :
    InnerProductSpace.IsRieszBasis ℂ
        (fun jn : Fin N × (Fin d → ℤ) ↦
          expBasisLp (multiCubeIco (fun k ↦ zLatticeVec (p k)))
            (volume_multiCubeIco_ne_top _) (zLatticeVec jn.2 + δ jn.1)) A B ↔
      0 < A ∧
        A ≤ (Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues
          (N - 1) ^ 2 ∧
        (Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues
          0 ^ 2 ≤ B := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))
  have hae : multiCubeIco (fun k ↦ zLatticeVec (p k)) =ᵐ[volume]
      a +ᵥ multiCube (fun k ↦ zLatticeVec (p k)) := by rw [multiCubeIco_eq_vadd_multiCube]
  rw [isRieszBasis_expBasisLp_congr_ae_iff (volume_multiCubeIco_ne_top _)
      (by rw [measure_vadd]; exact volume_multiCube_ne_top _) hae,
    isRieszBasis_expBasisLp_vadd_iff (volume_multiCube_ne_top _) a]
  exact isRieszBasis_multiCube_iff_bounds hN hp δ A B

/-- Convenience corollary for `multiCubeIco`: if `0 < A` and the phase matrix `Γ` satisfies the
uniform quadratic bounds `A * ‖u‖^2 ≤ ‖Γ u‖^2 ≤ B * ‖u‖^2` for all `u`, then the multi-cube
exponential family is an `(A, B)`-Riesz basis of `L²(multiCubeIco (zLatticeVec ∘ p))`. -/
theorem isRieszBasis_multiCubeIco_of_norm_bounds {d N : ℕ} (hN : 0 < N)
    {p : Fin N → (Fin d → ℤ)} (hp : Function.Injective p)
    (δ : Fin N → EuclideanSpace ℝ (Fin d)) {A B : ℝ} (hA : 0 < A)
    (hbounds : ∀ u : EuclideanSpace ℂ (Fin N),
      A * ‖u‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))) u‖ ^ 2 ∧
        ‖Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))) u‖ ^ 2 ≤
          B * ‖u‖ ^ 2) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun jn : Fin N × (Fin d → ℤ) ↦
        expBasisLp (multiCubeIco (fun k ↦ zLatticeVec (p k)))
          (volume_multiCubeIco_ne_top _) (zLatticeVec jn.2 + δ jn.1)) A B :=
  (isRieszBasis_multiCubeIco_iff_bounds hN hp δ A B).mpr
    ⟨hA, Matrix.le_sq_minSingularValue_of_forall_le hN fun u ↦ (hbounds u).1,
      Matrix.sq_maxSingularValue_le_of_forall_le hN fun u ↦ (hbounds u).2⟩

end MultiCubeRieszBasis

/-! ### 4. Two-cube examples -/

section Witnesses

/-- Example on `EuclideanSpace ℝ (Fin 1)` with two adjacent cubes (`p = ![0, 1]`, shifts
`δ = ![0, 1/2]`): the phase matrix `[[1, 1], [1, -1]]` has determinant `-2 ≠ 0`, optimal squared
singular values `σ_1(Γ)^2 = σ_0(Γ)^2 = 2`, and yields a `(2, 2)`-Riesz basis. -/
theorem exists_isRieszBasis_multiCube_finTwo :
    ∃ (p : Fin 2 → (Fin 1 → ℤ)) (δ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      Function.Injective p ∧
      (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))).det ≠ 0 ∧
      (Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues 1 ^ 2 =
        2 ∧
      (Matrix.toEuclideanLin (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k)))).singularValues 0 ^ 2 =
        2 ∧
      InnerProductSpace.IsRieszBasis ℂ
        (fun jn : Fin 2 × (Fin 1 → ℤ) ↦
          expBasisLp (multiCube (fun k ↦ zLatticeVec (p k)))
            (volume_multiCube_ne_top _) (zLatticeVec jn.2 + δ jn.1)) 2 2 := by
  let p : Fin 2 → (Fin 1 → ℤ) := ![0, fun _ ↦ 1]
  let δ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))]
  have hp : Function.Injective p := fun i j hij ↦ by
    have h0 := congrFun hij 0; fin_cases i <;> fin_cases j <;> simp [p] at h0 ⊢
  let Γ := expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))
  have hΓ00 : Γ 0 0 = 1 := by simp [Γ, δ, p]
  have hΓ01 : Γ 0 1 = 1 := by simp [Γ, δ, p]
  have hΓ10 : Γ 1 0 = 1 := by simp [Γ, p]
  have hΓ11 : Γ 1 1 = -1 := by
    simp only [Γ, expPhaseMatrix_apply, expBasisFun_eq_exp]
    rw [show ⟪δ 1, zLatticeVec (p 1)⟫_ℝ = 1 / 2 by simp [PiLp.inner_apply, δ, p],
      show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  have hdet : Γ.det ≠ 0 := by rw [Matrix.det_fin_two, hΓ00, hΓ01, hΓ10, hΓ11]; norm_num
  have hnorm_eq : ∀ u : EuclideanSpace ℂ (Fin 2),
      ‖Matrix.toEuclideanLin Γ u‖ ^ 2 = 2 * ‖u‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      show (Matrix.toEuclideanLin Γ u) 0 = u 0 + u 1 by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hΓ00, hΓ01],
      show (Matrix.toEuclideanLin Γ u) 1 = u 0 - u 1 by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hΓ10, hΓ11, sub_eq_add_neg]]
    linarith [parallelogram_law_with_norm (𝕜 := ℂ) (u 0) (u 1)]
  have hmin := Matrix.le_sq_minSingularValue_of_forall_le (by omega : 0 < 2) fun u ↦ (hnorm_eq u).ge
  have hmax := Matrix.sq_maxSingularValue_le_of_forall_le (by omega : 0 < 2) fun u ↦ (hnorm_eq u).le
  have hmono := (Matrix.toEuclideanLin Γ).sq_singularValues_antitone (Nat.zero_le 1)
  have hσ1 : (Matrix.toEuclideanLin Γ).singularValues 1 ^ 2 = 2 := by linarith
  have hσ0 : (Matrix.toEuclideanLin Γ).singularValues 0 ^ 2 = 2 := by linarith
  exact ⟨p, δ, hp, hdet, hσ1, hσ0,
    (isRieszBasis_multiCube_iff_bounds (by omega : 0 < 2) hp δ 2 2).mpr
      ⟨by norm_num, hσ1.ge, hσ0.le⟩⟩

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 1)` with two adjacent cubes (`p = ![0, 1]`
and identical shifts `δ = ![0, 0]`): the phase matrix is all ones (`det = 0`), so the family fails
to be a Riesz basis for any bounds `A, B`. -/
theorem exists_not_isRieszBasis_multiCube_finTwo :
    ∃ (p : Fin 2 → (Fin 1 → ℤ)) (δ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      Function.Injective p ∧
      (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))).det = 0 ∧
      ∀ A B : ℝ, ¬ InnerProductSpace.IsRieszBasis ℂ
        (fun jn : Fin 2 × (Fin 1 → ℤ) ↦
          expBasisLp (multiCube (fun k ↦ zLatticeVec (p k)))
            (volume_multiCube_ne_top _) (zLatticeVec jn.2 + δ jn.1)) A B := by
  let p : Fin 2 → (Fin 1 → ℤ) := ![0, fun _ ↦ 1]
  let δ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, 0]
  have hp : Function.Injective p := fun i j hij ↦ by
    have h0 := congrFun hij 0; fin_cases i <;> fin_cases j <;> simp [p] at h0 ⊢
  have hdet : (expPhaseMatrix δ (fun k ↦ zLatticeVec (p k))).det = 0 := by
    rw [Matrix.det_fin_two]; simp [δ]
  exact ⟨p, δ, hp, hdet, fun A B hb ↦
    (exists_isRieszBasis_multiCube_iff_det_ne_zero (by omega : 0 < 2) hp δ).mp ⟨A, B, hb⟩ hdet⟩

end Witnesses

end MeasureTheory
