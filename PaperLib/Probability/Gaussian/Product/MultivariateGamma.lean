module

public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
public import TauCeti.Probability.Distributions.Wishart.Transforms
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Multivariate Gamma Distributions and Diagonal-Sign Realizations

This module develops the Krishnamoorthy--Parthasarathy multivariate gamma distribution
(`PaperLib.ProbabilityTheory.HasMultivariateGammaLaw`), diagonal sign matrix conjugation and
principal submatrix closure, and canonical realizations via squared coordinates of centered
multivariate Gaussian vectors and diagonal entries of Gaussian-Gram and nonsingular Wishart random
matrices.

## Main declarations

- `PaperLib.Matrix.IsDiagSignMatrix`: diagonal matrices with diagonal entries in $\{1, -1\}$, with
  `_def`, `_iff`, diagonal/identity characterizations, involution properties, and congruence
  invariance lemmas.
- `PaperLib.ProbabilityTheory.HasMultivariateGammaLaw`: random vectors $X = (X_i)_{i \in \iota}$
  with almost surely nonnegative coordinates and local moment-generating function
  $\mathbb{E}[\exp(\sum_i t_i X_i)] = \det(I - \Sigma\,\mathrm{diag}(t))^{-\alpha}$, with
  `_def`, `_iff`, projection lemmas, `conj_diagSignMatrix`, and `submatrix`.
- `PaperLib.ProbabilityTheory.hasMultivariateGammaLaw_half_sq_id_multivariateGaussian` and
  `PaperLib.ProbabilityTheory.hasMultivariateGammaLaw_half_sq_multivariateGaussian`: half-squares
  $(X_i^2 / 2)_{i \in \iota}$ of a centered multivariate Gaussian vector have a multivariate gamma
  law with shape parameter $1 / 2$.
- `PaperLib.ProbabilityTheory.hasMultivariateGammaLaw_half_diag_wishartGramMeasure`: halved
  diagonal entries $(W_{ii} / 2)_{i \in \mathrm{Fin}\,d}$ of a Gaussian-Gram Wishart random matrix
  have a multivariate gamma law with shape parameter $\nu / 2$.
- `PaperLib.ProbabilityTheory.hasMultivariateGammaLaw_half_diag_nonsingularWishartMeasure_of_nonneg`
  and `PaperLib.ProbabilityTheory.hasMultivariateGammaLaw_half_diag_nonsingularWishartMeasure`:
  halved diagonal entries $(W_{ii} / 2)_{i \in \mathrm{Fin}\,d}$ of a nonsingular Wishart random
  matrix have a multivariate gamma law with shape parameter $n / 2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Matrix MatrixOrder NNReal Nat RealInnerProductSpace Topology

/-! ### Diagonal Sign Matrices -/

namespace PaperLib.Matrix

section DiagSignMatrix

variable {ι : Type*} [DecidableEq ι]

/-- A square real matrix `S` is a diagonal sign matrix if `S = Matrix.diagonal s` for some
sign vector `s : ι → ℝ` with `s i ∈ {1, -1}` for every `i`. -/
def IsDiagSignMatrix (S : Matrix ι ι ℝ) : Prop :=
  ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S = Matrix.diagonal s

theorem isDiagSignMatrix_def (S : Matrix ι ι ℝ) :
    IsDiagSignMatrix S ↔ ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S = Matrix.diagonal s :=
  Iff.rfl

@[grind =]
theorem isDiagSignMatrix_iff {S : Matrix ι ι ℝ} :
    IsDiagSignMatrix S ↔ ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S = Matrix.diagonal s :=
  Iff.rfl

theorem isDiagSignMatrix_diagonal_iff {s : ι → ℝ} :
    IsDiagSignMatrix (Matrix.diagonal s) ↔ ∀ i, s i = 1 ∨ s i = -1 := by
  constructor
  · rintro ⟨s', hs', heq⟩ i
    have hdiag : s i = s' i := by
      simpa using congr_arg (fun M : Matrix ι ι ℝ ↦ M i i) heq
    rw [hdiag]
    exact hs' i
  · exact fun hs ↦ ⟨s, hs, rfl⟩

theorem isDiagSignMatrix_one : IsDiagSignMatrix (1 : Matrix ι ι ℝ) :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, Matrix.diagonal_one.symm⟩

theorem IsDiagSignMatrix.transpose_eq {S : Matrix ι ι ℝ} (hS : IsDiagSignMatrix S) :
    Sᵀ = S := by
  rcases hS with ⟨s, _, rfl⟩
  exact Matrix.diagonal_transpose s

theorem IsDiagSignMatrix.conjTranspose_eq {S : Matrix ι ι ℝ} (hS : IsDiagSignMatrix S) :
    Sᴴ = S := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS.transpose_eq]

theorem IsDiagSignMatrix.mul_self_eq_one [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : IsDiagSignMatrix S) : S * S = 1 := by
  rcases hS with ⟨s, hs, rfl⟩
  rw [Matrix.diagonal_mul_diagonal]
  have hsq : (fun i ↦ s i * s i) = fun _ ↦ (1 : ℝ) := by
    ext i
    rcases hs i with h | h <;> simp [h]
  rw [hsq, Matrix.diagonal_one]

theorem IsDiagSignMatrix.isUnit [Fintype ι] {S : Matrix ι ι ℝ} (hS : IsDiagSignMatrix S) :
    IsUnit S :=
  isUnit_iff_exists.mpr ⟨S, hS.mul_self_eq_one, hS.mul_self_eq_one⟩

theorem IsDiagSignMatrix.diag_conj_eq [Fintype ι] {S : Matrix ι ι ℝ} (hS : IsDiagSignMatrix S)
    (A : Matrix ι ι ℝ) (i : ι) : (S * A * S) i i = A i i := by
  rcases hS with ⟨s, hs, rfl⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsq : s i * s i = 1 := by rcases hs i with h | h <;> simp [h]
  calc
    s i * A i i * s i = (s i * s i) * A i i := by ring
    _ = A i i := by rw [hsq, one_mul]

theorem IsDiagSignMatrix.posSemidef_conj_iff [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : IsDiagSignMatrix S) {A : Matrix ι ι ℝ} :
    (S * A * S).PosSemidef ↔ A.PosSemidef := by
  constructor
  · intro h
    have hconj := h.conjTranspose_mul_mul_same S
    have hsimp : Sᴴ * (S * A * S) * S = A := by
      rw [hS.conjTranspose_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS.mul_self_eq_one,
        Matrix.one_mul, Matrix.mul_assoc, hS.mul_self_eq_one, Matrix.mul_one]
    rwa [hsimp] at hconj
  · intro h
    have hconj := h.conjTranspose_mul_mul_same S
    rwa [hS.conjTranspose_eq] at hconj

theorem IsDiagSignMatrix.det_one_sub_conj_mul_diagonal [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : IsDiagSignMatrix S) (A : Matrix ι ι ℝ) (t : ι → ℝ) :
    (1 - (S * A * S) * Matrix.diagonal t).det = (1 - A * Matrix.diagonal t).det := by
  have hcomm : S * Matrix.diagonal t = Matrix.diagonal t * S := by
    rcases hS with ⟨s, _, rfl⟩
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    ring
  have hmul : (S * A * S) * Matrix.diagonal t = S * (A * Matrix.diagonal t) * S := by
    rw [Matrix.mul_assoc (S * A) S, hcomm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hmul, Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc (S * S),
    hS.mul_self_eq_one, Matrix.one_mul]

/-- For a positive-semidefinite matrix `A` and a diagonal sign matrix `S`, nonnegativity of all
entries of `S * A * S` is equivalent to nonnegativity of its off-diagonal entries, since the
diagonal entries of `S * A * S` agree with those of `A` and are automatically nonnegative. -/
theorem IsDiagSignMatrix.forall_nonneg_conj_iff [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : IsDiagSignMatrix S) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (∀ i j, 0 ≤ (S * A * S) i j) ↔ (∀ i j, i ≠ j → 0 ≤ (S * A * S) i j) := by
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hS.diag_conj_eq]
    exact hA.diag_nonneg
  · exact h i j hij

end DiagSignMatrix

end PaperLib.Matrix

/-! ### Krishnamoorthy--Parthasarathy Multivariate Gamma Law -/

namespace PaperLib.ProbabilityTheory

section MultivariateGammaLaw

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- A random vector `X : ι → Ω → ℝ` has the Krishnamoorthy--Parthasarathy multivariate gamma law
`HasMultivariateGammaLaw X α A P` with shape parameter `α ≥ 0` and positive-semidefinite matrix
parameter `A : Matrix ι ι ℝ` under a probability measure `P` if each coordinate `X i` is
`P`-almost everywhere measurable and almost surely nonnegative, and on some open cube `(-ε, ε)^ι`
around the origin `ω ↦ exp (∑ i, t i * X i ω)` is `P`-integrable and satisfies
`∫ ω, exp (∑ i, t i * X i ω) ∂P = det (1 - A * diagonal t) ^ (-α)`. -/
def HasMultivariateGammaLaw (X : ι → Ω → ℝ) (α : ℝ) (A : Matrix ι ι ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ 0 ≤ α ∧ A.PosSemidef ∧ (∀ i, AEMeasurable (X i) P) ∧
    (∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) ∧
    ∃ ε > 0, ∀ t : ι → ℝ, (∀ i, |t i| < ε) →
      Integrable (fun ω ↦ Real.exp (∑ i, t i * X i ω)) P ∧
        ∫ ω, Real.exp (∑ i, t i * X i ω) ∂P = (1 - A * Matrix.diagonal t).det ^ (-α)

theorem hasMultivariateGammaLaw_def (X : ι → Ω → ℝ) (α : ℝ) (A : Matrix ι ι ℝ) (P : Measure Ω) :
    HasMultivariateGammaLaw X α A P ↔
      IsProbabilityMeasure P ∧ 0 ≤ α ∧ A.PosSemidef ∧ (∀ i, AEMeasurable (X i) P) ∧
        (∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) ∧
        ∃ ε > 0, ∀ t : ι → ℝ, (∀ i, |t i| < ε) →
          Integrable (fun ω ↦ Real.exp (∑ i, t i * X i ω)) P ∧
            ∫ ω, Real.exp (∑ i, t i * X i ω) ∂P = (1 - A * Matrix.diagonal t).det ^ (-α) :=
  Iff.rfl

@[grind =]
theorem hasMultivariateGammaLaw_iff {X : ι → Ω → ℝ} {α : ℝ} {A : Matrix ι ι ℝ} {P : Measure Ω} :
    HasMultivariateGammaLaw X α A P ↔
      IsProbabilityMeasure P ∧ 0 ≤ α ∧ A.PosSemidef ∧ (∀ i, AEMeasurable (X i) P) ∧
        (∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) ∧
        ∃ ε > 0, ∀ t : ι → ℝ, (∀ i, |t i| < ε) →
          Integrable (fun ω ↦ Real.exp (∑ i, t i * X i ω)) P ∧
            ∫ ω, Real.exp (∑ i, t i * X i ω) ∂P = (1 - A * Matrix.diagonal t).det ^ (-α) :=
  Iff.rfl

namespace HasMultivariateGammaLaw

variable {X : ι → Ω → ℝ} {α : ℝ} {A : Matrix ι ι ℝ} {P : Measure Ω}

/-- The underlying measure of a multivariate gamma random vector is a probability measure. -/
theorem isProbabilityMeasure (h : HasMultivariateGammaLaw X α A P) : IsProbabilityMeasure P :=
  h.1

/-- The shape parameter `α` of a multivariate gamma law is nonnegative. -/
theorem shape_nonneg (h : HasMultivariateGammaLaw X α A P) : 0 ≤ α :=
  h.2.1

/-- The matrix parameter `A` of a multivariate gamma law is positive semidefinite. -/
theorem posSemidef (h : HasMultivariateGammaLaw X α A P) : A.PosSemidef :=
  h.2.2.1

/-- Each coordinate of a multivariate gamma random vector is `AEMeasurable`. -/
theorem aemeasurable (h : HasMultivariateGammaLaw X α A P) (i : ι) : AEMeasurable (X i) P :=
  h.2.2.2.1 i

/-- Each coordinate of a multivariate gamma random vector is almost surely nonnegative. -/
theorem ae_nonneg (h : HasMultivariateGammaLaw X α A P) (i : ι) : ∀ᵐ ω ∂P, 0 ≤ X i ω :=
  h.2.2.2.2.1 i

/-- Existence of a local open neighborhood `(-ε, ε)^ι` on which the moment-generating function is
integrable and equals `det (1 - A * diagonal t) ^ (-α)`. -/
theorem exists_mgf_eq (h : HasMultivariateGammaLaw X α A P) :
    ∃ ε > 0, ∀ t : ι → ℝ, (∀ i, |t i| < ε) →
      Integrable (fun ω ↦ Real.exp (∑ i, t i * X i ω)) P ∧
        ∫ ω, Real.exp (∑ i, t i * X i ω) ∂P = (1 - A * Matrix.diagonal t).det ^ (-α) :=
  h.2.2.2.2.2

/-- Conjugating the matrix parameter `A` by any diagonal sign matrix `S` preserves the multivariate
gamma law `HasMultivariateGammaLaw X α (S * A * S) P` without changing the random vector `X`. -/
theorem conj_diagSignMatrix (h : HasMultivariateGammaLaw X α A P) {S : Matrix ι ι ℝ}
    (hS : PaperLib.Matrix.IsDiagSignMatrix S) : HasMultivariateGammaLaw X α (S * A * S) P := by
  refine ⟨h.isProbabilityMeasure, h.shape_nonneg, hS.posSemidef_conj_iff.mpr h.posSemidef,
    h.aemeasurable, h.ae_nonneg, ?_⟩
  rcases h.exists_mgf_eq with ⟨ε, hε, hmgf⟩
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [hS.det_one_sub_conj_mul_diagonal]
  exact hmgf t ht

/-- Restricting the coordinates of a multivariate gamma random vector along an injective map
`f : κ → ι` yields a multivariate gamma random vector with principal submatrix parameter
`A.submatrix f f`. -/
theorem submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (h : HasMultivariateGammaLaw X α A P) {f : κ → ι} (hf : Function.Injective f) :
    HasMultivariateGammaLaw (fun k ω ↦ X (f k) ω) α (A.submatrix f f) P := by
  refine ⟨h.isProbabilityMeasure, h.shape_nonneg, h.posSemidef.submatrix f,
    fun k ↦ h.aemeasurable (f k), fun k ↦ h.ae_nonneg (f k), ?_⟩
  rcases h.exists_mgf_eq with ⟨ε, hε, hmgf⟩
  refine ⟨ε, hε, fun u hu ↦ ?_⟩
  let t : ι → ℝ := Function.extend f u (fun _ ↦ 0)
  have ht_apply (k : κ) : t (f k) = u k := hf.extend_apply u (fun _ ↦ 0) k
  have ht_notMem {i : ι} (hi : i ∉ Set.range f) : t i = 0 :=
    Function.extend_apply' u (fun _ ↦ 0) i hi
  have ht_bound (i : ι) : |t i| < ε := by
    by_cases hi : i ∈ Set.range f
    · rcases hi with ⟨k, rfl⟩
      rw [ht_apply]
      exact hu k
    · rw [ht_notMem hi, abs_zero]
      exact hε
  have hsum_eq (ω : Ω) : ∑ k : κ, u k * X (f k) ω = ∑ i : ι, t i * X i ω := by
    have himg : ∑ i ∈ Finset.univ.image f, t i * X i ω = ∑ k : κ, u k * X (f k) ω := by
      rw [Finset.sum_image fun a _ b _ hab ↦ hf hab]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ht_apply]
    rw [← himg]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : i ∉ Set.range f := by
      rintro ⟨k, rfl⟩
      exact hi (Finset.mem_image_of_mem f (Finset.mem_univ k))
    rw [ht_notMem hnot, zero_mul]
  have hdet_eq : (1 - A * Matrix.diagonal t).det =
      (1 - A.submatrix f f * Matrix.diagonal u).det := by
    let s : Finset ι := Finset.univ.image f
    let eκ : κ ≃ s := Equiv.ofBijective
      (fun k ↦ ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩)
      ⟨fun a b hab ↦ hf (Subtype.mk.inj hab), fun ⟨i, hi⟩ ↦ by
        rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩⟩
    let es : {x // x ∈ s} ⊕ {x // x ∉ s} ≃ ι := Equiv.sumCompl (fun x ↦ x ∈ s)
    let M : Matrix ι ι ℝ := 1 - A * Matrix.diagonal t
    have hM_blocks : M.submatrix es es =
        Matrix.fromBlocks
          (M.submatrix Subtype.val Subtype.val)
          0
          (M.submatrix Subtype.val Subtype.val)
          1 := by
      ext (i | i) (j | j)
      · rfl
      · dsimp [es, M]
        have hij : (i : ι) ≠ (j : ι) := fun heq ↦ j.2 (heq ▸ i.2)
        have hnot : (j : ι) ∉ Set.range f := by
          rintro ⟨k, hk⟩
          exact j.2 (hk ▸ Finset.mem_image_of_mem f (Finset.mem_univ k))
        simp [Matrix.one_apply_ne hij, Matrix.mul_diagonal, ht_notMem hnot]
      · rfl
      · dsimp [es, M]
        have hnot : (j : ι) ∉ Set.range f := by
          rintro ⟨k, hk⟩
          exact j.2 (hk ▸ Finset.mem_image_of_mem f (Finset.mem_univ k))
        simp [Matrix.one_apply, Subtype.ext_iff, Matrix.mul_diagonal, ht_notMem hnot]
    rw [← Matrix.det_submatrix_equiv_self es M, hM_blocks, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one, ← Matrix.det_submatrix_equiv_self eκ]
    congr 1
    ext k₁ k₂
    have heκ (k : κ) : ((eκ k : s) : ι) = f k := rfl
    simp [M, Matrix.submatrix_apply, heκ, Matrix.one_apply, hf.eq_iff, Matrix.mul_diagonal,
      ht_apply]
  rcases hmgf t ht_bound with ⟨hint, hval⟩
  have hfun_eq : (fun ω ↦ Real.exp (∑ k, u k * X (f k) ω)) =
      fun ω ↦ Real.exp (∑ i, t i * X i ω) := by
    ext ω
    rw [hsum_eq]
  rw [hfun_eq, ← hdet_eq]
  exact ⟨hint, hval⟩

end HasMultivariateGammaLaw

end MultivariateGammaLaw

/-! ### Concrete Instantiations: Gaussian Half-Squares and Wishart Half-Diagonals -/

section ConcreteInstantiations

/-- Uniform positive-definiteness radius for the sandwich pencil
`1 - CFC.sqrt A * diagonal t * CFC.sqrt A`. -/
private lemma exists_pos_posDef_one_sub_sqrt_mul_diagonal_mul_sqrt
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∃ ε > 0, ∀ t : ι → ℝ, (∀ i, |t i| < ε) →
      (1 - CFC.sqrt A * Matrix.diagonal t * CFC.sqrt A).PosDef := by
  let B : Matrix ι ι ℝ := CFC.sqrt A
  have hB_herm : B.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  have hB_symm : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB_herm.eq
  let F : ℝ := ∑ i : ι, ∑ j : ι, B i j ^ 2
  have hF_nonneg : 0 ≤ F :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hdenom_pos : 0 < 1 + F := by linarith
  refine ⟨(1 + F)⁻¹, inv_pos.mpr hdenom_pos, fun t ht ↦ ?_⟩
  have hM_herm : (B * Matrix.diagonal t * B).IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt A (Matrix.isHermitian_diagonal t)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_one.sub hM_herm) fun v hv ↦ ?_
  have hv_pos : 0 < ∑ j : ι, v j ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  let w : ι → ℝ := B.mulVec v
  have hw_bound : ∑ i : ι, w i ^ 2 ≤ F * ∑ j : ι, v j ^ 2 := by
    calc
      ∑ i : ι, w i ^ 2
          = ∑ i : ι, (∑ j : ι, B i j * v j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [w, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : ι, (∑ j : ι, B i j ^ 2) * (∑ j : ι, v j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) v
      _ = F * ∑ j : ι, v j ^ 2 := by rw [← Finset.sum_mul]
  have hquad_eq : dotProduct v ((B * Matrix.diagonal t * B).mulVec v) =
      ∑ i : ι, t i * w i ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hB_symm, ← Matrix.mulVec_mulVec]
    simp only [w, Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad_lt : dotProduct v ((B * Matrix.diagonal t * B).mulVec v) < ∑ j : ι, v j ^ 2 := by
    rw [hquad_eq]
    calc
      ∑ i : ι, t i * w i ^ 2
          ≤ ∑ i : ι, |t i| * w i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ ∑ i : ι, (1 + F)⁻¹ * w i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ht i).le (sq_nonneg _)
      _ = (1 + F)⁻¹ * ∑ i : ι, w i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + F)⁻¹ * (F * ∑ j : ι, v j ^ 2) :=
            mul_le_mul_of_nonneg_left hw_bound (inv_nonneg.mpr hdenom_pos.le)
      _ = ((1 + F)⁻¹ * F) * ∑ j : ι, v j ^ 2 := by ring
      _ < 1 * ∑ j : ι, v j ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ hv_pos
            rw [inv_mul_lt_iff₀' hdenom_pos]
            linarith
      _ = ∑ j : ι, v j ^ 2 := one_mul _
  have hvv : dotProduct v ((1 : Matrix ι ι ℝ).mulVec v) = ∑ j : ι, v j ^ 2 := by
    simp only [Matrix.one_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (v j)).symm
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hvv]
  linarith

/-- Under `multivariateGaussian 0 A` with `A.PosSemidef`, the coordinatewise half-squares
`fun i x ↦ x i ^ 2 / 2` follow the multivariate gamma law with shape parameter `1 / 2` and
matrix parameter `A`. -/
theorem hasMultivariateGammaLaw_half_sq_id_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    HasMultivariateGammaLaw (fun i (x : EuclideanSpace ℝ ι) ↦ x i ^ 2 / 2) (1 / 2) A
      (multivariateGaussian 0 A) := by
  refine ⟨inferInstance, by norm_num, hA, ?_, ?_, ?_⟩
  · intro i
    exact (((PiLp.continuous_apply 2 _ i).pow 2).div_const 2).measurable.aemeasurable
  · intro i
    exact Eventually.of_forall fun x ↦ div_nonneg (sq_nonneg _) (by norm_num)
  · obtain ⟨ε, hε, hpd⟩ := exists_pos_posDef_one_sub_sqrt_mul_diagonal_mul_sqrt A
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    let Θ : Matrix ι ι ℝ := Matrix.diagonal t
    have hΘ : Θ.IsHermitian := Matrix.isHermitian_diagonal t
    have hpencil : 1 - (2 * (1 / 2 : ℝ)) • (CFC.sqrt A * Θ * CFC.sqrt A) =
        1 - CFC.sqrt A * Θ * CFC.sqrt A := by
      ext i j; simp
    have hpen_pd : (1 - (2 * (1 / 2 : ℝ)) • (CFC.sqrt A * Θ * CFC.sqrt A)).PosDef := by
      rw [hpencil]
      exact hpd t ht
    have hquad_eq (x : EuclideanSpace ℝ ι) :
        (1 / 2 : ℝ) * ⟪x, Θ.toEuclideanLin x⟫ = ∑ i, t i * (x i ^ 2 / 2) := by
      have hquad : ⟪x, Θ.toEuclideanLin x⟫ = ∑ i, t i * x i ^ 2 := by
        simp only [Θ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have happly : ((Matrix.diagonal t).toEuclideanLin x).ofLp i = t i * x.ofLp i := by
          rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
        rw [happly]
        ring
      rw [hquad, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_mem :=
      (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff
        A hΘ (1 / 2)).mpr hpen_pd
    rw [integrableExpSet, Set.mem_ofPred_eq] at hint_mem
    have hfun_eq : (fun x : EuclideanSpace ℝ ι ↦ Real.exp (∑ i, t i * (x i ^ 2 / 2))) =
        fun x ↦ Real.exp ((1 / 2 : ℝ) * ⟪x, Θ.toEuclideanLin x⟫) := by
      ext x
      rw [hquad_eq]
    have hmgf :=
      TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian hA hΘ hpen_pd
    have hdet_eq : (1 - (2 * (1 / 2 : ℝ)) • (Θ * A)).det = (1 - A * Matrix.diagonal t).det := by
      have h1 : (1 : Matrix ι ι ℝ) - (2 * (1 / 2 : ℝ)) • (Θ * A) = 1 - Θ * A := by
        ext i j; simp
      rw [h1, Matrix.det_one_sub_mul_comm]
    refine ⟨hfun_eq ▸ hint_mem, ?_⟩
    rw [hfun_eq, ← mgf, hmgf, hdet_eq]
    norm_num

/-- If `X : Ω → EuclideanSpace ℝ ι` has centered multivariate Gaussian law
`multivariateGaussian 0 A` with `A.PosSemidef`, then `(fun i ω ↦ X ω i ^ 2 / 2)` follows the
multivariate gamma law with shape parameter `1 / 2` and matrix parameter `A`. -/
theorem hasMultivariateGammaLaw_half_sq_multivariateGaussian {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {X : Ω → EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ}
    {P : Measure Ω} (hX : HasLaw X (multivariateGaussian 0 A) P) (hA : A.PosSemidef) :
    HasMultivariateGammaLaw (fun i ω ↦ X ω i ^ 2 / 2) (1 / 2) A P := by
  have hid := hasMultivariateGammaLaw_half_sq_id_multivariateGaussian hA
  refine ⟨hX.isProbabilityMeasure, hid.shape_nonneg, hA, ?_, ?_, ?_⟩
  · intro i
    exact (((PiLp.continuous_apply 2 _ i).pow 2).div_const
      2).measurable.aemeasurable.comp_aemeasurable hX.aemeasurable
  · intro i
    exact Eventually.of_forall fun ω ↦ div_nonneg (sq_nonneg _) (by norm_num)
  · rcases hid.exists_mgf_eq with ⟨ε, hε, hmgf⟩
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    rcases hmgf t ht with ⟨hint, hval⟩
    refine ⟨hX.integrable_fun_comp hint, ?_⟩
    have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ Real.exp (∑ i, t i * (x i ^ 2 / 2))) := by
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ ?_)
      exact continuous_const.mul (((PiLp.continuous_apply 2 _ i).pow 2).div_const 2)
    rw [← hX.integral_comp hcont.aestronglyMeasurable] at hval
    exact hval

/-- Diagonal matrix bundled into `selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)`. -/
private def diagonalSelfAdjoint {d : ℕ} (t : Fin d → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨Matrix.diagonal t, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_diagonal t)⟩

private lemma trace_diagonalSelfAdjoint_mul_half {d : ℕ} (t : Fin d → ℝ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    (1 / 2 : ℝ) * (((diagonalSelfAdjoint t : Matrix (Fin d) (Fin d) ℝ) *
        (W : Matrix (Fin d) (Fin d) ℝ)).trace) =
      ∑ i : Fin d, t i * ((W : Matrix (Fin d) (Fin d) ℝ) i i / 2) := by
  simp only [diagonalSelfAdjoint, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If `W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)` has the Gaussian-Gram Wishart
law `TauCeti.Probability.wishartGramMeasure ν A` with `A.PosSemidef`, then its halved diagonal
entries `(fun i ω ↦ (W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2)` follow the multivariate gamma law
with shape parameter `(ν : ℝ) / 2` and matrix parameter `A`. -/
theorem hasMultivariateGammaLaw_half_diag_wishartGramMeasure {d ν : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hW : HasLaw W (TauCeti.Probability.wishartGramMeasure ν A) P) (hA : A.PosSemidef) :
    HasMultivariateGammaLaw
      (fun i ω ↦ (W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2) ((ν : ℝ) / 2) A P := by
  refine ⟨hW.isProbabilityMeasure, by positivity, hA, ?_, ?_, ?_⟩
  · intro i
    exact (((selfAdjoint.measurable_coe_apply i i).div_const 2).aemeasurable).comp_aemeasurable
      hW.aemeasurable
  · intro i
    have hae_psd : ∀ᵐ ω ∂P, (W ω : Matrix (Fin d) (Fin d) ℝ).PosSemidef := by
      have hmeas : Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (B : Matrix (Fin d) (Fin d) ℝ).PosSemidef) :=
        measurableSet_setOfPred.mp <|
          (_root_.isClosed_setOfPred_posSemidef (n := Fin d) (R := ℝ)).measurableSet.preimage
            continuous_subtype_val.measurable
      exact (hW.ae_iff hmeas).mpr (TauCeti.Probability.ae_posSemidef_wishartGramMeasure ν A)
    filter_upwards [hae_psd] with ω hpsd
    exact div_nonneg hpsd.diag_nonneg (by norm_num)
  · obtain ⟨ε, hε, hpd⟩ := exists_pos_posDef_one_sub_sqrt_mul_diagonal_mul_sqrt A
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    let Θ := diagonalSelfAdjoint t
    have hpencil : 1 - (2 * (1 / 2 : ℝ)) •
        (CFC.sqrt A * (Θ : Matrix (Fin d) (Fin d) ℝ) * CFC.sqrt A) =
        1 - CFC.sqrt A * Matrix.diagonal t * CFC.sqrt A := by
      ext i j; simp [Θ, diagonalSelfAdjoint]
    have hpen_pd : (1 - (2 * (1 / 2 : ℝ)) •
        (CFC.sqrt A * (Θ : Matrix (Fin d) (Fin d) ℝ) * CFC.sqrt A)).PosDef := by
      rw [hpencil]
      exact hpd t ht
    have hint_law : Integrable
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp ((1 / 2 : ℝ) *
            (((Θ : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ)).trace)))
        (TauCeti.Probability.wishartGramMeasure ν A) := by
      rcases Nat.eq_zero_or_pos ν with rfl | hν
      · have hset := TauCeti.Probability.integrableExpSet_trace_mul_wishartGramMeasure_zero Θ A
        have hmem : (1 / 2 : ℝ) ∈ integrableExpSet
            (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
              ((Θ : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ)).trace)
            (TauCeti.Probability.wishartGramMeasure 0 A) := by
          rw [hset]; trivial
        simpa [integrableExpSet] using hmem
      · have hmem :=
          (TauCeti.Probability.mem_integrableExpSet_trace_mul_wishartGramMeasure_iff
            (Θ := Θ) hν A (1 / 2)).mpr hpen_pd
        simpa [integrableExpSet] using hmem
    have hfun_law :
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp (∑ i : Fin d, t i * ((B : Matrix (Fin d) (Fin d) ℝ) i i / 2))) =
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp ((1 / 2 : ℝ) *
            (((Θ : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ)).trace))) := by
      ext B
      rw [trace_diagonalSelfAdjoint_mul_half]
    have hint_P : Integrable
        (fun ω ↦ Real.exp (∑ i : Fin d, t i * ((W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2))) P :=
      hW.integrable_fun_comp (hfun_law ▸ hint_law)
    have hmgf := TauCeti.Probability.mgf_trace_mul_wishartGramMeasure ν hA hpen_pd
    have hdet_eq : (1 - (2 * (1 / 2 : ℝ)) • ((Θ : Matrix (Fin d) (Fin d) ℝ) * A)).det =
        (1 - A * Matrix.diagonal t).det := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) -
          (2 * (1 / 2 : ℝ)) • ((Θ : Matrix (Fin d) (Fin d) ℝ) * A) =
          1 - Matrix.diagonal t * A := by
        ext i j; simp [Θ, diagonalSelfAdjoint]
      rw [h1, Matrix.det_one_sub_mul_comm]
    have hexp_eq : (-(ν : ℝ) / 2 : ℝ) = -((ν : ℝ) / 2) := by ring
    refine ⟨hint_P, ?_⟩
    have hcont : Continuous
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp ((1 / 2 : ℝ) *
            (((Θ : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ)).trace))) :=
      selfAdjoint.continuous_exp_trace_mul_coe Θ (1 / 2)
    have hint_eq := hW.integral_comp (hfun_law ▸ hcont.aestronglyMeasurable)
    dsimp [Function.comp_def] at hint_eq
    rw [hint_eq, hfun_law, ← mgf, hmgf, hdet_eq, hexp_eq]

/-- If `W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)` has the nonsingular Wishart
law `TauCeti.Probability.nonsingularWishartMeasure n A` with `A.PosDef`, `(d : ℝ) - 1 < n`, and
`0 ≤ n` (automatic whenever `0 < d`), then its halved diagonal entries
`(fun i ω ↦ (W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2)` follow the multivariate gamma law with
shape parameter `n / 2` and matrix parameter `A`. -/
theorem hasMultivariateGammaLaw_half_diag_nonsingularWishartMeasure_of_nonneg {d : ℕ} {n : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hW : HasLaw W (TauCeti.Probability.nonsingularWishartMeasure n A) P)
    (hA : A.PosDef) (hn : (d : ℝ) - 1 < n) (hn₀ : 0 ≤ n) :
    HasMultivariateGammaLaw
      (fun i ω ↦ (W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2) (n / 2) A P := by
  have : IsProbabilityMeasure (TauCeti.Probability.nonsingularWishartMeasure n A) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure hA hn
  refine ⟨hW.isProbabilityMeasure, by positivity, hA.posSemidef, ?_, ?_, ?_⟩
  · intro i
    exact (((selfAdjoint.measurable_coe_apply i i).div_const 2).aemeasurable).comp_aemeasurable
      hW.aemeasurable
  · intro i
    have hae_pd : ∀ᵐ ω ∂P, (W ω : Matrix (Fin d) (Fin d) ℝ).PosDef := by
      have hmeas : Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (B : Matrix (Fin d) (Fin d) ℝ).PosDef) :=
        measurableSet_setOfPred.mp (TauCeti.measurableSet_posDefMatrix d)
      exact (hW.ae_iff hmeas).mpr (TauCeti.Probability.ae_posDef_nonsingularWishartMeasure n A)
    filter_upwards [hae_pd] with ω hpd
    exact div_nonneg hpd.posSemidef.diag_nonneg (by norm_num)
  · obtain ⟨ε, hε, hpd⟩ := exists_pos_posDef_one_sub_sqrt_mul_diagonal_mul_sqrt A
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    let Θ := diagonalSelfAdjoint t
    have hpencil : 1 - (2 * (1 / 2 : ℝ)) •
        (CFC.sqrt A * (Θ : Matrix (Fin d) (Fin d) ℝ) * CFC.sqrt A) =
        1 - CFC.sqrt A * Matrix.diagonal t * CFC.sqrt A := by
      ext i j; simp [Θ, diagonalSelfAdjoint]
    have hpen_pd : (1 - (2 * (1 / 2 : ℝ)) •
        (CFC.sqrt A * (Θ : Matrix (Fin d) (Fin d) ℝ) * CFC.sqrt A)).PosDef := by
      rw [hpencil]
      exact hpd t ht
    have hint_law : Integrable
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp ((1 / 2 : ℝ) *
            (((Θ : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ)).trace)))
        (TauCeti.Probability.nonsingularWishartMeasure n A) := by
      have hmem :=
        (TauCeti.Probability.mem_integrableExpSet_trace_mul_nonsingularWishartMeasure_iff
          (Θ := Θ) hA hn (1 / 2)).mpr hpen_pd
      simpa [integrableExpSet] using hmem
    have hfun_law :
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp (∑ i : Fin d, t i * ((B : Matrix (Fin d) (Fin d) ℝ) i i / 2))) =
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp ((1 / 2 : ℝ) *
            (((Θ : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ)).trace))) := by
      ext B
      rw [trace_diagonalSelfAdjoint_mul_half]
    have hint_P : Integrable
        (fun ω ↦ Real.exp (∑ i : Fin d, t i * ((W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2))) P :=
      hW.integrable_fun_comp (hfun_law ▸ hint_law)
    have hmgf := TauCeti.Probability.mgf_trace_mul_nonsingularWishartMeasure hA hn hpen_pd
    have hdet_eq : (1 - (2 * (1 / 2 : ℝ)) • ((Θ : Matrix (Fin d) (Fin d) ℝ) * A)).det =
        (1 - A * Matrix.diagonal t).det := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) -
          (2 * (1 / 2 : ℝ)) • ((Θ : Matrix (Fin d) (Fin d) ℝ) * A) =
          1 - Matrix.diagonal t * A := by
        ext i j; simp [Θ, diagonalSelfAdjoint]
      rw [h1, Matrix.det_one_sub_mul_comm]
    have hexp_eq : (-n / 2 : ℝ) = -(n / 2) := by ring
    refine ⟨hint_P, ?_⟩
    have hcont : Continuous
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          Real.exp ((1 / 2 : ℝ) *
            (((Θ : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin d) ℝ)).trace))) :=
      selfAdjoint.continuous_exp_trace_mul_coe Θ (1 / 2)
    have hint_eq := hW.integral_comp (hfun_law ▸ hcont.aestronglyMeasurable)
    dsimp [Function.comp_def] at hint_eq
    rw [hint_eq, hfun_law, ← mgf, hmgf, hdet_eq, hexp_eq]

/-- In positive dimension `d` (`[NeZero d]`), if `W` has the nonsingular Wishart law
`TauCeti.Probability.nonsingularWishartMeasure n A` with `A.PosDef` and `(d : ℝ) - 1 < n`, then
its halved diagonal entries `(fun i ω ↦ (W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2)` follow the
multivariate gamma law with shape parameter `n / 2` and matrix parameter `A`. -/
theorem hasMultivariateGammaLaw_half_diag_nonsingularWishartMeasure {d : ℕ} [NeZero d] {n : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hW : HasLaw W (TauCeti.Probability.nonsingularWishartMeasure n A) P)
    (hA : A.PosDef) (hn : (d : ℝ) - 1 < n) :
    HasMultivariateGammaLaw
      (fun i ω ↦ (W ω : Matrix (Fin d) (Fin d) ℝ) i i / 2) (n / 2) A P := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  exact hasMultivariateGammaLaw_half_diag_nonsingularWishartMeasure_of_nonneg hW hA hn (by linarith)

end ConcreteInstantiations

end PaperLib.ProbabilityTheory

end

end
