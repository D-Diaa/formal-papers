module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Trial Wave Function Spectral Bounds for Symmetric Operators and Hermitian Matrices

For a symmetric linear operator `H` on a finite-dimensional inner product space `E` over `𝕜`
(`ℝ` or `ℂ`) or a finite Hermitian matrix `A`, an orthonormal family of trial wave functions
`ψ₁, …, ψₘ` with small residual norms `‖H ψₖ - E₀ ψₖ‖ ≤ δ` forces `m` eigenvalues of `H` (counted
with multiplicity) to cluster near `E₀` in mean square:
`∑ k : Fin m, (λ_{σ k} - E₀) ^ 2 ≤ m * δ ^ 2`.

In particular:
* For a single normalized trial vector (`m = 1`), at least one eigenvalue lies within `δ` of `E₀`.
* For two orthogonal normalized trial vectors (`m = 2`), two distinct eigenvalue indices `i₁ ≠ i₂`
  satisfy `(λ_{i₁} - E₀) ^ 2 + (λ_{i₂} - E₀) ^ 2 ≤ 2 * δ ^ 2`, hence
  `|λ_{i₁} - E₀| ≤ √2 * δ` and `|λ_{i₂} - E₀| ≤ √2 * δ`.

## Main declarations

* `LinearMap.IsSymmetric.exists_embedding_sum_sq_eigenvalues_sub_le`: `m`-vector trial wave
  function spectral bound for symmetric operators.
* `LinearMap.IsSymmetric.exists_abs_eigenvalue_sub_le`: single trial vector spectral bound for
  symmetric operators.
* `LinearMap.IsSymmetric.exists_two_sq_eigenvalue_sub_le` and
  `LinearMap.IsSymmetric.exists_two_abs_eigenvalue_sub_le_sqrt_two`: two orthogonal trial vector
  spectral bounds for symmetric operators.
* `Matrix.IsHermitian.exists_embedding_sum_sq_eigenvalues₀_sub_le`,
  `Matrix.IsHermitian.exists_abs_eigenvalues₀_sub_le`,
  `Matrix.IsHermitian.exists_two_sq_eigenvalues₀_sub_le`, and
  `Matrix.IsHermitian.exists_two_abs_eigenvalues₀_sub_le_sqrt_two`: corresponding bounds for
  Hermitian matrices in decreasing eigenvalue enumeration `eigenvalues₀`.
* `Matrix.trialWaveFunction_single_sharpness_witness_fin_two` and
  `Matrix.trialWaveFunction_two_sharpness_witness_fin_two`: concrete `2 × 2` Hermitian matrix
  non-vacuity and equality-sharpness witnesses.
-/

public section

open Module Finset
open scoped InnerProductSpace

namespace LinearMap

namespace IsSymmetric

section OperatorHelpers

private lemma orthonormal_fin_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {ψ : E} (hψ : ‖ψ‖ = 1) :
    Orthonormal 𝕜 (fun _ : Fin 1 ↦ ψ) :=
  ⟨fun _ ↦ hψ, fun {i j} hij ↦ False.elim (hij (Subsingleton.elim i j))⟩

private lemma orthonormal_fin_two {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {ψ₁ ψ₂ : E} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    (horth : ⟪ψ₁, ψ₂⟫_𝕜 = 0) :
    Orthonormal 𝕜 ![ψ₁, ψ₂] := by
  refine ⟨fun k ↦ ?_, fun {i j} hij ↦ ?_⟩
  · fin_cases k
    · exact hψ₁
    · exact hψ₂
  · fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact horth
    · change ⟪ψ₂, ψ₁⟫_𝕜 = 0
      rw [← inner_conj_symm, horth, map_zero]
    · exact False.elim (hij rfl)

private lemma isSymmetric_sub_smul_id {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {H : E →ₗ[𝕜] E} (hH : H.IsSymmetric) (E₀ : ℝ) :
    (H - (E₀ : 𝕜) • LinearMap.id).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, hH x y]

private lemma isSymmetric_comp_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric) :
    (A ∘ₗ A).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.comp_apply]
  rw [hA (A x) y, hA x (A y)]

private lemma re_inner_comp_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (x : E) :
    RCLike.re ⟪(A ∘ₗ A) x, x⟫_𝕜 = ‖A x‖ ^ 2 := by
  rw [LinearMap.comp_apply, hA (A x) x, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma eigenvalues_sq_sub_smul_id {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {n : ℕ} {H : E →ₗ[𝕜] E}
    (hH : H.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (E₀ : ℝ) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n,
      (isSymmetric_comp_self (isSymmetric_sub_smul_id hH E₀)).eigenvalues hn j =
        (hH.eigenvalues hn (π j) - E₀) ^ 2 := by
  let A : E →ₗ[𝕜] E := H - (E₀ : 𝕜) • LinearMap.id
  let μ : Fin n → ℝ := fun i ↦ (hH.eigenvalues hn i - E₀) ^ 2
  let π : Equiv.Perm (Fin n) := Tuple.sortDesc μ
  let w : OrthonormalBasis (Fin n) 𝕜 E := (hH.eigenvectorBasis hn).reindex π.symm
  have hAw : ∀ i : Fin n, A (w i) = ((hH.eigenvalues hn (π i) - E₀ : ℝ) : 𝕜) • w i := fun i ↦ by
    simp only [A, w, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hH.apply_eigenvectorBasis hn (π i), RCLike.ofReal_sub, sub_smul]
  have hTw : ∀ i : Fin n, (A ∘ₗ A) (w i) = ((μ (π i) : ℝ) : 𝕜) • w i := fun i ↦ by
    simp only [LinearMap.comp_apply, hAw i, map_smul, smul_smul, μ]
    congr 1; push_cast; ring
  have hTeig := (isSymmetric_comp_self (isSymmetric_sub_smul_id hH E₀)).eigenvalues_eq_of_eigenbasis
    hn w (Tuple.antitone_sortDesc μ) hTw
  exact ⟨π, fun j ↦ congrFun hTeig j⟩

private lemma exists_isometry_of_orthonormal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {m : ℕ} {ψ : Fin m → E} (hψ : Orthonormal 𝕜 ψ) :
    ∃ ι : EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] E,
      ∀ k : Fin m, ι (EuclideanSpace.basisFun (Fin m) 𝕜 k) = ψ k := by
  let ι₀ : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] E :=
    { toFun := fun x ↦ ∑ k : Fin m, x k • ψ k
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hinner : ∀ x y : EuclideanSpace 𝕜 (Fin m), ⟪ι₀ x, ι₀ y⟫_𝕜 = ⟪x, y⟫_𝕜 := fun x y ↦ by
    simp only [ι₀, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    have horth : ∀ i j : Fin m, ⟪ψ i, ψ j⟫_𝕜 = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp hψ
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PiLp.inner_apply, RCLike.inner_apply]
  have hnorm : ∀ x : EuclideanSpace 𝕜 (Fin m), ‖ι₀ x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖ι₀ x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hre : RCLike.re ⟪ι₀ x, ι₀ x⟫_𝕜 = RCLike.re ⟪x, x⟫_𝕜 := congrArg RCLike.re (hinner x x)
      simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre
    nlinarith [norm_nonneg (ι₀ x), norm_nonneg x]
  refine ⟨⟨ι₀, hnorm⟩, fun k ↦ ?_⟩
  simp [ι₀, EuclideanSpace.basisFun_apply]

private lemma exists_symmetric_compression {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] {T : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric) (ι : F →ₗᵢ[𝕜] E) :
    ∃ S : F →ₗ[𝕜] F, S.IsSymmetric ∧ ∀ x : F, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜 := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  refine ⟨LinearMap.adjoint ι.toLinearMap ∘ₗ T ∘ₗ ι.toLinearMap, ?_, fun x ↦ ?_⟩
  · intro x y
    change ⟪LinearMap.adjoint ι.toLinearMap (T (ι x)), y⟫_𝕜 =
      ⟪x, LinearMap.adjoint ι.toLinearMap (T (ι y))⟫_𝕜
    rw [LinearMap.adjoint_inner_left ι.toLinearMap y (T (ι x)),
      LinearMap.adjoint_inner_right ι.toLinearMap x (T (ι y))]
    exact hT (ι x) (ι y)
  · change ⟪LinearMap.adjoint ι.toLinearMap (T (ι x)), x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜
    exact LinearMap.adjoint_inner_left ι.toLinearMap x (T (ι x))

end OperatorHelpers

section OperatorBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Operator Trial Wave Function Bound.** For a symmetric endomorphism `H` on an
`n`-dimensional inner product space `E` and an orthonormal family `ψ : Fin m → E` satisfying
`‖H (ψ k) - (E₀ : 𝕜) • ψ k‖ ≤ δ` for all `k`, there exists an embedding `σ : Fin m ↪ Fin n`
selecting `m` eigenvalues of `H` (counted with multiplicity) such that
`∑ k : Fin m, (hH.eigenvalues hn (σ k) - E₀) ^ 2 ≤ (m : ℝ) * δ ^ 2`. -/
theorem exists_embedding_sum_sq_eigenvalues_sub_le
    {n m : ℕ} {H : E →ₗ[𝕜] E} (hH : H.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {E₀ δ : ℝ} (hδ : 0 ≤ δ) {ψ : Fin m → E} (hψ : Orthonormal 𝕜 ψ)
    (hres : ∀ k : Fin m, ‖H (ψ k) - (E₀ : 𝕜) • ψ k‖ ≤ δ) :
    ∃ σ : Fin m ↪ Fin n,
      ∑ k : Fin m, (hH.eigenvalues hn (σ k) - E₀) ^ 2 ≤ (m : ℝ) * δ ^ 2 := by
  let A : E →ₗ[𝕜] E := H - (E₀ : 𝕜) • LinearMap.id
  have hA : A.IsSymmetric := isSymmetric_sub_smul_id hH E₀
  have hT : (A ∘ₗ A).IsSymmetric := isSymmetric_comp_self hA
  obtain ⟨π, hTeig⟩ := eigenvalues_sq_sub_smul_id hH hn E₀
  have hmn : m ≤ n := by
    simpa only [Fintype.card_fin, hn] using hψ.linearIndependent.fintype_card_le_finrank
  let b := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨ι, hι⟩ := exists_isometry_of_orthonormal hψ
  obtain ⟨S, hS, hST⟩ := exists_symmetric_compression hT ι
  have hinterlace : ∀ k : Fin m,
      hT.eigenvalues hn (Fin.cast (Nat.add_sub_of_le hmn) (k.addNat (n - m))) ≤
        hS.eigenvalues finrank_euclideanSpace_fin k :=
    hT.eigenvalues_le_eigenvalues_of_isometry' hS hn finrank_euclideanSpace_fin ι hST hmn
  let τ : Fin m ↪ Fin n :=
    ⟨fun k ↦ Fin.cast (Nat.add_sub_of_le hmn) (k.addNat (n - m)), fun _ _ hk ↦
      Fin.ext (by simpa [Fin.ext_iff] using hk)⟩
  refine ⟨τ.trans π.toEmbedding, ?_⟩
  have hsum_eq :
      ∑ k : Fin m, (hH.eigenvalues hn ((τ.trans π.toEmbedding) k) - E₀) ^ 2 =
        ∑ k : Fin m, hT.eigenvalues hn (τ k) :=
    Finset.sum_congr rfl fun k _ ↦ (hTeig (τ k)).symm
  rw [hsum_eq]
  calc
    ∑ k : Fin m, hT.eigenvalues hn (τ k)
        ≤ ∑ k : Fin m, hS.eigenvalues finrank_euclideanSpace_fin k :=
          Finset.sum_le_sum fun k _ ↦ hinterlace k
    _ = RCLike.re (S.trace 𝕜 (EuclideanSpace 𝕜 (Fin m))) :=
          (hS.re_trace_eq_sum_eigenvalues finrank_euclideanSpace_fin).symm
    _ = ∑ k : Fin m, RCLike.re ⟪b k, S (b k)⟫_𝕜 := by
          rw [LinearMap.trace_eq_sum_inner S b, map_sum]
    _ = ∑ k : Fin m, RCLike.re ⟪S (b k), b k⟫_𝕜 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← inner_conj_symm, RCLike.conj_re]
    _ = ∑ k : Fin m, ‖A (ψ k)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hST (b k), hι k, re_inner_comp_self hA (ψ k)]
    _ ≤ ∑ _k : Fin m, δ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦
            sq_le_sq' (by linarith [norm_nonneg (A (ψ k)), hδ]) (hres k)
    _ = (m : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Single Trial Wave Function Bound (Operator Form).** If a unit vector `ψ` satisfies
`‖H ψ - (E₀ : 𝕜) • ψ‖ ≤ δ` (`0 ≤ δ`) for a symmetric operator `H`, then `H` has at least one
eigenvalue `λᵢ` with `|λᵢ - E₀| ≤ δ`. -/
theorem exists_abs_eigenvalue_sub_le
    {n : ℕ} {H : E →ₗ[𝕜] E} (hH : H.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {E₀ δ : ℝ} (hδ : 0 ≤ δ) {ψ : E} (hψ : ‖ψ‖ = 1)
    (hres : ‖H ψ - (E₀ : 𝕜) • ψ‖ ≤ δ) :
    ∃ i : Fin n, |hH.eigenvalues hn i - E₀| ≤ δ := by
  obtain ⟨σ, hsum⟩ := hH.exists_embedding_sum_sq_eigenvalues_sub_le hn hδ
    (orthonormal_fin_one hψ) (fun _ ↦ hres)
  simp only [Fin.sum_univ_one, Nat.cast_one, one_mul] at hsum
  exact ⟨σ 0, abs_le.mpr (abs_le_of_sq_le_sq' hsum hδ)⟩

/-- **Two Orthogonal Trial Wave Functions Sum-of-Squares Bound (Operator Form).** If two
orthogonal unit vectors `ψ₁, ψ₂` satisfy `‖H ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ` and
`‖H ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ`, then there exist distinct indices `i₁ ≠ i₂` such that
`(hH.eigenvalues hn i₁ - E₀) ^ 2 + (hH.eigenvalues hn i₂ - E₀) ^ 2 ≤ 2 * δ ^ 2`. -/
theorem exists_two_sq_eigenvalue_sub_le
    {n : ℕ} {H : E →ₗ[𝕜] E} (hH : H.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {E₀ δ : ℝ} (hδ : 0 ≤ δ) {ψ₁ ψ₂ : E} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    (horth : ⟪ψ₁, ψ₂⟫_𝕜 = 0)
    (hres₁ : ‖H ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ)
    (hres₂ : ‖H ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧
      (hH.eigenvalues hn i₁ - E₀) ^ 2 + (hH.eigenvalues hn i₂ - E₀) ^ 2 ≤ 2 * δ ^ 2 := by
  have hres : ∀ k : Fin 2, ‖H (![ψ₁, ψ₂] k) - (E₀ : 𝕜) • ![ψ₁, ψ₂] k‖ ≤ δ := fun k ↦ by
    fin_cases k
    · exact hres₁
    · exact hres₂
  obtain ⟨σ, hsum⟩ := hH.exists_embedding_sum_sq_eigenvalues_sub_le hn hδ
    (orthonormal_fin_two hψ₁ hψ₂ horth) hres
  simp only [Fin.sum_univ_two] at hsum
  exact ⟨σ 0, σ 1, σ.injective.ne (by decide), hsum⟩

/-- **Two Orthogonal Trial Wave Functions Bound (Operator Form).** If two orthogonal unit vectors
`ψ₁, ψ₂` satisfy `‖H ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ` and `‖H ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ` (`0 ≤ δ`),
then there exist distinct indices `i₁ ≠ i₂` such that `|λ_{i₁} - E₀| ≤ Real.sqrt 2 * δ` and
`|λ_{i₂} - E₀| ≤ Real.sqrt 2 * δ`. -/
theorem exists_two_abs_eigenvalue_sub_le_sqrt_two
    {n : ℕ} {H : E →ₗ[𝕜] E} (hH : H.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {E₀ δ : ℝ} (hδ : 0 ≤ δ) {ψ₁ ψ₂ : E} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    (horth : ⟪ψ₁, ψ₂⟫_𝕜 = 0)
    (hres₁ : ‖H ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ)
    (hres₂ : ‖H ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧
      |hH.eigenvalues hn i₁ - E₀| ≤ Real.sqrt 2 * δ ∧
      |hH.eigenvalues hn i₂ - E₀| ≤ Real.sqrt 2 * δ := by
  obtain ⟨i₁, i₂, hne, hsum⟩ :=
    hH.exists_two_sq_eigenvalue_sub_le hn hδ hψ₁ hψ₂ horth hres₁ hres₂
  have hr2 : 0 ≤ Real.sqrt 2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
  have hsq2 : 2 * δ ^ 2 = (Real.sqrt 2 * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨i₁, i₂, hne, ?_, ?_⟩
  · have h1 : (hH.eigenvalues hn i₁ - E₀) ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 := by
      linarith [sq_nonneg (hH.eigenvalues hn i₂ - E₀)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 hr2)
  · have h2 : (hH.eigenvalues hn i₂ - E₀) ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 := by
      linarith [sq_nonneg (hH.eigenvalues hn i₁ - E₀)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h2 hr2)

end OperatorBounds

end IsSymmetric

end LinearMap

namespace Matrix

namespace IsHermitian

section MatrixBounds

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Hermitian Matrix Trial Wave Function Bound.** For a Hermitian matrix `A : Matrix ι ι 𝕜`
and an orthonormal family `ψ : Fin m → EuclideanSpace 𝕜 ι` satisfying
`‖A.toEuclideanLin (ψ k) - (E₀ : 𝕜) • ψ k‖ ≤ δ` for all `k`, there exists an embedding
`σ : Fin m ↪ Fin (Fintype.card ι)` such that
`∑ k : Fin m, (hA.eigenvalues₀ (σ k) - E₀) ^ 2 ≤ (m : ℝ) * δ ^ 2`. -/
theorem exists_embedding_sum_sq_eigenvalues₀_sub_le
    {m : ℕ} {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {E₀ δ : ℝ} (hδ : 0 ≤ δ)
    {ψ : Fin m → EuclideanSpace 𝕜 ι} (hψ : Orthonormal 𝕜 ψ)
    (hres : ∀ k : Fin m, ‖A.toEuclideanLin (ψ k) - (E₀ : 𝕜) • ψ k‖ ≤ δ) :
    ∃ σ : Fin m ↪ Fin (Fintype.card ι),
      ∑ k : Fin m, (hA.eigenvalues₀ (σ k) - E₀) ^ 2 ≤ (m : ℝ) * δ ^ 2 :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).exists_embedding_sum_sq_eigenvalues_sub_le
    finrank_euclideanSpace hδ hψ hres

/-- **Single Trial Wave Function Bound (Hermitian Matrix Form).** If a unit vector
`ψ : EuclideanSpace 𝕜 ι` satisfies `‖A.toEuclideanLin ψ - (E₀ : 𝕜) • ψ‖ ≤ δ` (`0 ≤ δ`), then
`A` has at least one sorted eigenvalue `hA.eigenvalues₀ i` with `|hA.eigenvalues₀ i - E₀| ≤ δ`. -/
theorem exists_abs_eigenvalues₀_sub_le
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {E₀ δ : ℝ} (hδ : 0 ≤ δ)
    {ψ : EuclideanSpace 𝕜 ι} (hψ : ‖ψ‖ = 1)
    (hres : ‖A.toEuclideanLin ψ - (E₀ : 𝕜) • ψ‖ ≤ δ) :
    ∃ i : Fin (Fintype.card ι), |hA.eigenvalues₀ i - E₀| ≤ δ :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).exists_abs_eigenvalue_sub_le
    finrank_euclideanSpace hδ hψ hres

/-- **Two Orthogonal Trial Wave Functions Sum-of-Squares Bound (Hermitian Matrix Form).**
If two orthogonal unit vectors `ψ₁, ψ₂ : EuclideanSpace 𝕜 ι` satisfy
`‖A.toEuclideanLin ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ` and
`‖A.toEuclideanLin ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ`, then there exist distinct indices `i₁ ≠ i₂` such
that `(hA.eigenvalues₀ i₁ - E₀) ^ 2 + (hA.eigenvalues₀ i₂ - E₀) ^ 2 ≤ 2 * δ ^ 2`. -/
theorem exists_two_sq_eigenvalues₀_sub_le
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {E₀ δ : ℝ} (hδ : 0 ≤ δ)
    {ψ₁ ψ₂ : EuclideanSpace 𝕜 ι} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    (horth : ⟪ψ₁, ψ₂⟫_𝕜 = 0)
    (hres₁ : ‖A.toEuclideanLin ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ)
    (hres₂ : ‖A.toEuclideanLin ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ) :
    ∃ i₁ i₂ : Fin (Fintype.card ι), i₁ ≠ i₂ ∧
      (hA.eigenvalues₀ i₁ - E₀) ^ 2 + (hA.eigenvalues₀ i₂ - E₀) ^ 2 ≤ 2 * δ ^ 2 :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).exists_two_sq_eigenvalue_sub_le
    finrank_euclideanSpace hδ hψ₁ hψ₂ horth hres₁ hres₂

/-- **Two Orthogonal Trial Wave Functions Bound (Hermitian Matrix Form).** If two orthogonal unit
vectors `ψ₁, ψ₂ : EuclideanSpace 𝕜 ι` satisfy `‖A.toEuclideanLin ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ` and
`‖A.toEuclideanLin ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ` (`0 ≤ δ`), then there exist distinct indices
`i₁ ≠ i₂` such that `|hA.eigenvalues₀ i₁ - E₀| ≤ Real.sqrt 2 * δ` and
`|hA.eigenvalues₀ i₂ - E₀| ≤ Real.sqrt 2 * δ`. -/
theorem exists_two_abs_eigenvalues₀_sub_le_sqrt_two
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {E₀ δ : ℝ} (hδ : 0 ≤ δ)
    {ψ₁ ψ₂ : EuclideanSpace 𝕜 ι} (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1)
    (horth : ⟪ψ₁, ψ₂⟫_𝕜 = 0)
    (hres₁ : ‖A.toEuclideanLin ψ₁ - (E₀ : 𝕜) • ψ₁‖ ≤ δ)
    (hres₂ : ‖A.toEuclideanLin ψ₂ - (E₀ : 𝕜) • ψ₂‖ ≤ δ) :
    ∃ i₁ i₂ : Fin (Fintype.card ι), i₁ ≠ i₂ ∧
      |hA.eigenvalues₀ i₁ - E₀| ≤ Real.sqrt 2 * δ ∧
      |hA.eigenvalues₀ i₂ - E₀| ≤ Real.sqrt 2 * δ :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).exists_two_abs_eigenvalue_sub_le_sqrt_two
    finrank_euclideanSpace hδ hψ₁ hψ₂ horth hres₁ hres₂

end MatrixBounds

end IsHermitian

section Witness

variable {𝕜 : Type*} [RCLike 𝕜]

private def diagZeroTwoMatrix : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.diagonal ![(0 : 𝕜), 2]

private lemma isHermitian_diagZeroTwoMatrix : (diagZeroTwoMatrix (𝕜 := 𝕜)).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagZeroTwoMatrix]

private lemma toEuclideanLin_diagZeroTwoMatrix_swap (i : Fin 2) :
    (diagZeroTwoMatrix (𝕜 := 𝕜)).toEuclideanLin
        ((EuclideanSpace.basisFun (Fin 2) 𝕜).reindex (Equiv.swap 0 1) i) =
      ((![(2 : ℝ), 0] i : ℝ) : 𝕜) •
        ((EuclideanSpace.basisFun (Fin 2) 𝕜).reindex (Equiv.swap 0 1) i) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [diagZeroTwoMatrix, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      toLpLin_apply, RCLike.ofReal_ofNat]

private lemma eigenvalues₀_diagZeroTwoMatrix :
    (isHermitian_diagZeroTwoMatrix (𝕜 := 𝕜)).eigenvalues₀ = ![(2 : ℝ), 0] := by
  have hanti : Antitone (![(2 : ℝ), 0] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hsym := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagZeroTwoMatrix (𝕜 := 𝕜))
  simpa only [Matrix.IsHermitian.eigenvalues₀] using
    hsym.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace
      ((EuclideanSpace.basisFun (Fin 2) 𝕜).reindex (Equiv.swap 0 1)) hanti
      (toEuclideanLin_diagZeroTwoMatrix_swap (𝕜 := 𝕜))

/-- **Single Trial Vector Sharpness Witness (`2 × 2` Diagonal Matrix).** On `A = diag(0, 2)`
over `𝕜`, the unit basis vector `ψ = e₀` with `E₀ = 1` has residual norm `‖A ψ - ψ‖ = 1`
(`δ = 1`), and both sorted eigenvalues `2` and `0` satisfy `|λᵢ - 1| = 1`, showing that the
single-vector bound `∃ i, |λᵢ - E₀| ≤ δ` is attained with equality and cannot be tightened. -/
theorem trialWaveFunction_single_sharpness_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (hA : A.IsHermitian) (ψ : EuclideanSpace 𝕜 (Fin 2)),
      ‖ψ‖ = 1 ∧ ‖A.toEuclideanLin ψ - ((1 : ℝ) : 𝕜) • ψ‖ ≤ 1 ∧
        (∃ i : Fin 2, |hA.eigenvalues₀ i - 1| ≤ 1) ∧
        ∀ i : Fin 2, |hA.eigenvalues₀ i - 1| = 1 := by
  let A := diagZeroTwoMatrix (𝕜 := 𝕜)
  have hA : A.IsHermitian := isHermitian_diagZeroTwoMatrix
  let ψ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.basisFun (Fin 2) 𝕜 0
  have hψ : ‖ψ‖ = 1 := (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal.1 0
  have hres_eq : A.toEuclideanLin ψ - ((1 : ℝ) : 𝕜) • ψ = -ψ := by
    ext j
    fin_cases j <;>
      simp [A, ψ, diagZeroTwoMatrix, EuclideanSpace.basisFun_apply, toLpLin_apply]
  have hres : ‖A.toEuclideanLin ψ - ((1 : ℝ) : 𝕜) • ψ‖ ≤ 1 := by
    rw [hres_eq, norm_neg, hψ]
  refine ⟨A, hA, ψ, hψ, hres, hA.exists_abs_eigenvalues₀_sub_le zero_le_one hψ hres, fun i ↦ ?_⟩
  have heig : hA.eigenvalues₀ = ![(2 : ℝ), 0] := eigenvalues₀_diagZeroTwoMatrix
  rw [heig]
  fin_cases i <;> norm_num

private lemma norm_inv_sqrt_two_smul_add_or_sub (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    ‖((Real.sqrt 2 : ℝ)⁻¹ : 𝕜) • (e 0 + (s : 𝕜) • e 1)‖ = 1 := by
  intro e
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_norm : ‖((Real.sqrt 2 : ℝ)⁻¹ : 𝕜)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    simp only [norm_inv, RCLike.norm_ofReal, abs_of_pos hsqrt_pos, inv_pow]
    rw [Real.sq_sqrt (by norm_num)]
  have hs_sq : ‖(s : 𝕜)‖ ^ 2 = 1 := by
    rw [RCLike.norm_ofReal, sq_abs]
    rcases hs with rfl | rfl <;> norm_num
  have horth : ⟪e 0, (s : 𝕜) • e 1⟫_𝕜 = 0 := by
    rw [inner_smul_right, e.orthonormal.2 (by decide), mul_zero]
  have hsq : ‖((Real.sqrt 2 : ℝ)⁻¹ : 𝕜) • (e 0 + (s : 𝕜) • e 1)‖ ^ 2 = 1 := by
    rw [norm_smul, mul_pow, hc_norm, norm_add_sq (𝕜 := 𝕜) (e 0) ((s : 𝕜) • e 1),
      horth, RCLike.zero_re, mul_zero, add_zero, e.orthonormal.1 0, norm_smul, mul_pow,
      hs_sq, e.orthonormal.1 1]
    norm_num
  nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ)⁻¹ : 𝕜) • (e 0 + (s : 𝕜) • e 1))]

private lemma residual_diagZeroTwoMatrix_hadamard (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    let ψ : EuclideanSpace 𝕜 (Fin 2) := ((Real.sqrt 2 : ℝ)⁻¹ : 𝕜) • (e 0 + (s : 𝕜) • e 1)
    ‖(diagZeroTwoMatrix (𝕜 := 𝕜)).toEuclideanLin ψ - ((0 : ℝ) : 𝕜) • ψ‖ ≤ Real.sqrt 2 := by
  intro e ψ
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2c_norm : ‖(2 : 𝕜) * ((Real.sqrt 2 : ℝ)⁻¹ : 𝕜) * (s : 𝕜)‖ = Real.sqrt 2 := by
    rw [norm_mul, norm_mul, show (2 : 𝕜) = ((2 : ℝ) : 𝕜) by norm_cast, norm_inv,
      RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (by norm_num), abs_of_pos hsqrt_pos]
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hs_abs, mul_one]
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    conv_lhs =>
      lhs
      rw [h2]
    rw [mul_inv_cancel_right₀ hsqrt_pos.ne']
  have hAψ : (diagZeroTwoMatrix (𝕜 := 𝕜)).toEuclideanLin ψ - ((0 : ℝ) : 𝕜) • ψ =
      ((2 : 𝕜) * ((Real.sqrt 2 : ℝ)⁻¹ : 𝕜) * (s : 𝕜)) • e 1 := by
    ext j
    fin_cases j <;>
      simp [ψ, e, diagZeroTwoMatrix, EuclideanSpace.basisFun_apply, toLpLin_apply,
        mulVec_diagonal, RCLike.real_smul_eq_coe_mul]
    ring
  rw [hAψ, norm_smul, h2c_norm, e.orthonormal.1 1, mul_one]

/-- **Two Orthogonal Trial Vectors Sharpness Witness (`2 × 2` Diagonal Matrix).** On
`A = diag(0, 2)` over `𝕜`, the orthonormal vectors `ψ₁ = (e₀ + e₁) / √2` and
`ψ₂ = (e₀ - e₁) / √2` with `E₀ = 0` both have residual norm `√2` (`δ = √2`), while the
eigenvalues `2` and `0` satisfy `(2 - 0) ^ 2 + (0 - 0) ^ 2 = 4 = 2 * δ ^ 2` and
`|2 - 0| = 2 = √2 * δ`, showing simultaneous sharpness of both the sum-of-squares bound and
the `√2 * δ` individual eigenvalue bound. -/
theorem trialWaveFunction_two_sharpness_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (hA : A.IsHermitian)
      (ψ₁ ψ₂ : EuclideanSpace 𝕜 (Fin 2)),
      ‖ψ₁‖ = 1 ∧ ‖ψ₂‖ = 1 ∧ ⟪ψ₁, ψ₂⟫_𝕜 = 0 ∧
        ‖A.toEuclideanLin ψ₁ - ((0 : ℝ) : 𝕜) • ψ₁‖ ≤ Real.sqrt 2 ∧
        ‖A.toEuclideanLin ψ₂ - ((0 : ℝ) : 𝕜) • ψ₂‖ ≤ Real.sqrt 2 ∧
        (∃ i₁ i₂ : Fin 2, i₁ ≠ i₂ ∧
          |hA.eigenvalues₀ i₁ - 0| ≤ Real.sqrt 2 * Real.sqrt 2 ∧
          |hA.eigenvalues₀ i₂ - 0| ≤ Real.sqrt 2 * Real.sqrt 2) ∧
        (hA.eigenvalues₀ 0 - 0) ^ 2 + (hA.eigenvalues₀ 1 - 0) ^ 2 = 2 * (Real.sqrt 2) ^ 2 ∧
        |hA.eigenvalues₀ 0 - 0| = Real.sqrt 2 * Real.sqrt 2 ∧
        ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ →
          Real.sqrt 2 * Real.sqrt 2 ≤
            max |hA.eigenvalues₀ i₁ - 0| |hA.eigenvalues₀ i₂ - 0| := by
  let A := diagZeroTwoMatrix (𝕜 := 𝕜)
  have hA : A.IsHermitian := isHermitian_diagZeroTwoMatrix
  let e := EuclideanSpace.basisFun (Fin 2) 𝕜
  let c : 𝕜 := ((Real.sqrt 2 : ℝ)⁻¹ : 𝕜)
  let ψ₁ : EuclideanSpace 𝕜 (Fin 2) := c • (e 0 + ((1 : ℝ) : 𝕜) • e 1)
  let ψ₂ : EuclideanSpace 𝕜 (Fin 2) := c • (e 0 + ((-1 : ℝ) : 𝕜) • e 1)
  have hψ₁ : ‖ψ₁‖ = 1 := norm_inv_sqrt_two_smul_add_or_sub (𝕜 := 𝕜) 1 (Or.inl rfl)
  have hψ₂ : ‖ψ₂‖ = 1 := norm_inv_sqrt_two_smul_add_or_sub (𝕜 := 𝕜) (-1) (Or.inr rfl)
  have horth : ⟪ψ₁, ψ₂⟫_𝕜 = 0 := by
    have he00 : ⟪e 0, e 0⟫_𝕜 = 1 := by simp
    have he11 : ⟪e 1, e 1⟫_𝕜 = 1 := by simp
    have he01 : ⟪e 0, e 1⟫_𝕜 = 0 := e.orthonormal.2 (by decide)
    have he10 : ⟪e 1, e 0⟫_𝕜 = 0 := e.orthonormal.2 (by decide)
    simp only [ψ₁, ψ₂, RCLike.ofReal_one, one_smul, RCLike.ofReal_neg, neg_smul,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_neg_right,
      he00, he11, he01, he10]
    ring
  have hres₁ : ‖A.toEuclideanLin ψ₁ - ((0 : ℝ) : 𝕜) • ψ₁‖ ≤ Real.sqrt 2 :=
    residual_diagZeroTwoMatrix_hadamard (𝕜 := 𝕜) 1 (Or.inl rfl)
  have hres₂ : ‖A.toEuclideanLin ψ₂ - ((0 : ℝ) : 𝕜) • ψ₂‖ ≤ Real.sqrt 2 :=
    residual_diagZeroTwoMatrix_hadamard (𝕜 := 𝕜) (-1) (Or.inr rfl)
  have heig : hA.eigenvalues₀ = ![(2 : ℝ), 0] := eigenvalues₀_diagZeroTwoMatrix
  refine ⟨A, hA, ψ₁, ψ₂, hψ₁, hψ₂, horth, hres₁, hres₂,
    hA.exists_two_abs_eigenvalues₀_sub_le_sqrt_two (Real.sqrt_nonneg 2) hψ₁ hψ₂ horth hres₁ hres₂,
    ?_, ?_, fun i₁ i₂ hij ↦ ?_⟩
  · rw [heig]
    change (2 - 0 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = 2 * (Real.sqrt 2) ^ 2
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [heig]
    change |(2 : ℝ) - 0| = Real.sqrt 2 * Real.sqrt 2
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  · rw [heig, Real.mul_self_sqrt (by norm_num)]
    fin_cases i₁ <;> fin_cases i₂
    · exact False.elim (hij rfl)
    · norm_num
    · norm_num
    · exact False.elim (hij rfl)

end Witness

end Matrix
