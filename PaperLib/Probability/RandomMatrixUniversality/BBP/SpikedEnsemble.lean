module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeUniversality
public import PaperLib.Probability.RandomMatrixUniversality.PainleveTracyWidom
public import PaperLib.Probability.RandomMatrixUniversality.SilversteinResolvent
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.PhaseTransition
public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Spiked Sample Covariance Matrices, Top Eigenpairs, and Asymptotic Eigenvectors

Under standard Lean axioms, definitions and basic spectral properties for finite-rank spiked
sample covariance
matrices (`spikedSampleCov`), sorted top eigenvalues and canonical eigenvectors
(`spikedTopEigenvalue`, `spikedTopEigenvector`), soft-edge Airy-scale rescaling
(`bbpRescaledTopEigenvalue`), asymptotic unit eigenvector sequences
(`IsAsymptoticUnitEigenvectorSeq`), and finite-sample Frobenius excess-loss identities
(`gavishDonoho_excessLoss_eq_sq`, `sInf_frobenius_norm_sq_spikedCovariance_sub_Ici`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius NNReal

namespace ProbabilityTheory

/-! ### Under standard Lean axioms, spiked sample covariance, top eigenvalues, and asymptotic
eigenvectors -/

/-- Finite-rank spiked sample covariance matrix `Q = Σ^{1/2} X Xᴴ Σ^{1/2}` with unit-bulk
multi-spiked population covariance `Σ = I_p + V diag(θ) Vᴴ`. -/
def spikedSampleCov {p n r : ℕ} (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  (Matrix.multiSpikedCovariance 1 θ V).anisotropicSampleCov X

/-- Definitional expansion of `ProbabilityTheory.spikedSampleCov`. -/
theorem spikedSampleCov_def {p n r : ℕ} (θ : Fin r → ℝ) (V : Matrix (Fin p) (Fin r) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) :
    spikedSampleCov θ V X = (Matrix.multiSpikedCovariance 1 θ V).anisotropicSampleCov X := (rfl)

/-- Every `spikedSampleCov θ V X` is positive semidefinite. -/
theorem posSemidef_spikedSampleCov {p n r : ℕ} (θ : Fin r → ℝ)
    (V : Matrix (Fin p) (Fin r) ℂ) (X : Matrix (Fin p) (Fin n) ℂ) :
    (spikedSampleCov θ V X).PosSemidef := Matrix.posSemidef_anisotropicSampleCov _ _

/-- Every `spikedSampleCov θ V X` is Hermitian. -/
theorem isHermitian_spikedSampleCov {p n r : ℕ} (θ : Fin r → ℝ)
    (V : Matrix (Fin p) (Fin r) ℂ) (X : Matrix (Fin p) (Fin n) ℂ) :
    (spikedSampleCov θ V X).IsHermitian := Matrix.isHermitian_anisotropicSampleCov _ _

/-- For `r = 0`, `spikedSampleCov` reduces to the unspiked sample covariance `X * Xᴴ`. -/
@[simp, grind =]
theorem spikedSampleCov_zero_rank {p n : ℕ} (θ : Fin 0 → ℝ) (V : Matrix (Fin p) (Fin 0) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) : spikedSampleCov θ V X = X * Xᴴ := by
  have h1 : Matrix.multiSpikedCovariance 1 θ V = (1 : Matrix (Fin p) (Fin p) ℂ) := by
    ext i j; simp [Matrix.one_apply]
  rw [spikedSampleCov_def, h1, Matrix.anisotropicSampleCov_one]

/-- For `r = 1`, `spikedSampleCov` equals the anisotropic sample covariance of
`Matrix.spikedCovariance 1 θ v`. -/
theorem spikedSampleCov_rank_one_anisotropic {p n : ℕ} (θ : ℝ) (v : Fin p → ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) :
    spikedSampleCov (fun _ : Fin 1 ↦ θ) (Matrix.of fun i _ ↦ v i) X =
      (Matrix.spikedCovariance 1 θ v).anisotropicSampleCov X := by
  rw [spikedSampleCov_def, Matrix.multiSpikedCovariance_unique]; rfl

/-- For `r = 1`, `-1 ≤ θ`, and unit `v`, `spikedSampleCov` agrees with the explicit symmetric
coloring product `spikedColoring 1 θ v * X * Xᴴ * spikedColoring 1 θ v`. -/
theorem spikedSampleCov_rank_one_eq {p n : ℕ} {θ : ℝ} (hθ : -1 ≤ θ) {v : Fin p → ℂ}
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (X : Matrix (Fin p) (Fin n) ℂ) :
    spikedSampleCov (fun _ : Fin 1 ↦ θ) (Matrix.of fun i _ ↦ v i) X =
      Matrix.spikedColoring 1 θ v * X * Xᴴ * Matrix.spikedColoring 1 θ v := by
  rw [spikedSampleCov_rank_one_anisotropic, Matrix.anisotropicSampleCov_def]
  have hmul : Matrix.spikedColoring 1 θ v * Matrix.spikedColoring 1 θ v =
      Matrix.spikedCovariance 1 θ v :=
    Matrix.spikedColoring_mul_self zero_le_one (by linarith) hv
  have hnonneg : (0 : Matrix (Fin p) (Fin p) ℂ) ≤ Matrix.spikedColoring 1 θ v :=
    (Matrix.posSemidef_spikedColoring 1 θ hv).nonneg
  rw [CFC.sqrt_unique hmul hnonneg]

/-- The `(j + 1)`-th largest eigenvalue `hQ.eigenvalues₀ ⟨j, _⟩` of a Hermitian `p × p` matrix `Q`
when `j < p`, and `0` otherwise. -/
def spikedTopEigenvalue {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℂ)
    (hQ : Q.IsHermitian) (j : ℕ) : ℝ :=
  if hj : j < p then hQ.eigenvalues₀ ⟨j, by simpa using hj⟩ else 0

/-- Definitional expansion of `ProbabilityTheory.spikedTopEigenvalue`. -/
theorem spikedTopEigenvalue_def {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℂ) (hQ : Q.IsHermitian)
    (j : ℕ) :
    spikedTopEigenvalue Q hQ j =
      if hj : j < p then hQ.eigenvalues₀ ⟨j, by simpa using hj⟩ else 0 := (rfl)

/-- For `j < p`, `spikedTopEigenvalue Q hQ j` equals `hQ.eigenvalues₀ ⟨j, _⟩`. -/
theorem spikedTopEigenvalue_of_lt {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℂ} (hQ : Q.IsHermitian)
    {j : ℕ} (hj : j < p) :
    spikedTopEigenvalue Q hQ j = hQ.eigenvalues₀ ⟨j, by simpa using hj⟩ := by
  simp [spikedTopEigenvalue_def, hj]

/-- For `p ≤ j`, `spikedTopEigenvalue Q hQ j = 0`. -/
theorem spikedTopEigenvalue_of_ge {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℂ} (hQ : Q.IsHermitian)
    {j : ℕ} (hj : p ≤ j) : spikedTopEigenvalue Q hQ j = 0 := by
  simp [spikedTopEigenvalue_def, not_lt.mpr hj]

/-- Canonical unit eigenvector of a Hermitian `p × p` matrix `Q` associated with
`hQ.eigenvalues₀ ⟨j, _⟩` when `j < p`, and `0` otherwise. -/
def spikedTopEigenvector {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℂ) (hQ : Q.IsHermitian) (j : ℕ) :
    EuclideanSpace ℂ (Fin p) :=
  if hj : j < p then
    hQ.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))) ⟨j, by simpa using hj⟩)
  else 0

/-- Definitional expansion of `ProbabilityTheory.spikedTopEigenvector`. -/
theorem spikedTopEigenvector_def {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℂ) (hQ : Q.IsHermitian)
    (j : ℕ) :
    spikedTopEigenvector Q hQ j =
      if hj : j < p then
        hQ.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
            ⟨j, by simpa using hj⟩)
      else 0 := (rfl)

/-- For `j < p`, `spikedTopEigenvector Q hQ j` has unit Euclidean norm. -/
theorem norm_spikedTopEigenvector {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℂ} (hQ : Q.IsHermitian)
    {j : ℕ} (hj : j < p) : ‖spikedTopEigenvector Q hQ j‖ = 1 := by
  simp only [spikedTopEigenvector_def, hj, ↓reduceDIte]
  exact hQ.eigenvectorBasis.orthonormal.1 _

/-- For `j < p`, `spikedTopEigenvector Q hQ j` is an eigenvector of `Q` with eigenvalue
`hQ.eigenvalues₀ ⟨j, _⟩`. -/
theorem toEuclideanLin_spikedTopEigenvector {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℂ}
    (hQ : Q.IsHermitian) {j : ℕ} (hj : j < p) :
    Matrix.toEuclideanLin Q (spikedTopEigenvector Q hQ j) =
      ((hQ.eigenvalues₀ ⟨j, by simpa using hj⟩ : ℝ) : ℂ) •
        spikedTopEigenvector Q hQ j := by
  simp only [spikedTopEigenvector_def, hj, ↓reduceDIte]
  set k : Fin p :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))) ⟨j, by simpa using hj⟩
  have heig : hQ.eigenvalues k = hQ.eigenvalues₀ ⟨j, by simpa using hj⟩ := by
    simp [k, Matrix.IsHermitian.eigenvalues]
  ext i
  have hmv := congr_fun (hQ.mulVec_eigenvectorBasis k) i
  simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, heig] using hmv

/-- Soft-edge Airy-scale rescaled largest eigenvalue
`(n ^ (2 / 3) / σ_MP(p / n)) * (λ₁(Q) - a_+(p / n))` of a Hermitian `p × p` sample covariance
matrix `Q` at sample size `n`. -/
def bbpRescaledTopEigenvalue {p : ℕ} (n : ℕ) (Q : Matrix (Fin p) (Fin p) ℂ)
    (hQ : Q.IsHermitian) : ℝ :=
  ((n : ℝ) ^ ((2 : ℝ) / 3) / marchenkoPasturEdgeScale ((p : ℝ) / n)) *
    (spikedTopEigenvalue Q hQ 0 - marchenkoPasturUpperEdge ((p : ℝ) / n))

/-- Definitional expansion of `ProbabilityTheory.bbpRescaledTopEigenvalue`. -/
theorem bbpRescaledTopEigenvalue_def {p : ℕ} (n : ℕ) (Q : Matrix (Fin p) (Fin p) ℂ)
    (hQ : Q.IsHermitian) :
    bbpRescaledTopEigenvalue n Q hQ =
      ((n : ℝ) ^ ((2 : ℝ) / 3) / marchenkoPasturEdgeScale ((p : ℝ) / n)) *
        (spikedTopEigenvalue Q hQ 0 - marchenkoPasturUpperEdge ((p : ℝ) / n)) := (rfl)

/-- For `0 < p`, `bbpRescaledTopEigenvalue` evaluates via `hQ.eigenvalues₀ ⟨0, _⟩`. -/
theorem bbpRescaledTopEigenvalue_of_pos {p : ℕ} (n : ℕ) {Q : Matrix (Fin p) (Fin p) ℂ}
    (hQ : Q.IsHermitian) (hp : 0 < p) :
    bbpRescaledTopEigenvalue n Q hQ =
      ((n : ℝ) ^ ((2 : ℝ) / 3) / marchenkoPasturEdgeScale ((p : ℝ) / n)) *
        (hQ.eigenvalues₀ ⟨0, by simpa using hp⟩ -
          marchenkoPasturUpperEdge ((p : ℝ) / n)) := by
  rw [bbpRescaledTopEigenvalue_def, spikedTopEigenvalue_of_lt hQ hp]

/-- Predicate asserting that `(uHat n)` is almost surely eventually a unit eigenvector of `Q n`
corresponding to the `(j + 1)`-th largest eigenvalue `(hQ n ω).eigenvalues₀ ⟨j, _⟩`. -/
def IsAsymptoticUnitEigenvectorSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {pDim : ℕ → ℕ} (Q : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ)
    (hQ : ∀ n, ∀ ω, (Q n ω).IsHermitian) (j : ℕ)
    (uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n))) : Prop :=
  ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ∃ hj : j < pDim n, ‖uHat n ω‖ = 1 ∧
    Matrix.toEuclideanLin (Q n ω) (uHat n ω) =
      (((hQ n ω).eigenvalues₀ ⟨j, by simpa using hj⟩ : ℝ) : ℂ) • uHat n ω

/-- Definitional unfolding of `ProbabilityTheory.IsAsymptoticUnitEigenvectorSeq`. -/
@[simp, grind =]
theorem isAsymptoticUnitEigenvectorSeq_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {pDim : ℕ → ℕ} (Q : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ)
    (hQ : ∀ n, ∀ ω, (Q n ω).IsHermitian) (j : ℕ)
    (uHat : ∀ n, Ω → EuclideanSpace ℂ (Fin (pDim n))) :
    IsAsymptoticUnitEigenvectorSeq P Q hQ j uHat ↔
      ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ∃ hj : j < pDim n, ‖uHat n ω‖ = 1 ∧
        Matrix.toEuclideanLin (Q n ω) (uHat n ω) =
          (((hQ n ω).eigenvalues₀ ⟨j, by simpa using hj⟩ : ℝ) : ℂ) • uHat n ω :=
  Iff.rfl

/-- If `(pDim n : ℝ) / n → γ > 0`, then every fixed index `j : ℕ` eventually satisfies
`j < pDim n`. -/
theorem eventually_lt_pDim_of_tendsto_ratio {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n : ℕ ↦ (pDim n : ℝ) / n) atTop (nhds γ)) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, j < pDim n := by
  have hev : ∀ᶠ n : ℕ in atTop, γ / 2 < (pDim n : ℝ) / n :=
    hratio.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 * ((j : ℝ) + 1)) / γ)
  refine Filter.eventually_atTop.mpr ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hnpos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (zero_lt_one.trans_le ((le_max_right _ 1).trans hn))
  have hp_gt : (γ / 2) * n < pDim n := (lt_div_iff₀ hnpos).mp (hN₁ n hn1)
  have hj_lt : (j : ℝ) + 1 < (γ / 2) * n := by
    have hmul := (div_lt_iff₀ hγ).mp (hN₂.trans_le (Nat.cast_le.mpr hn2))
    linarith
  exact Nat.cast_lt.mp (show (j : ℝ) < (pDim n : ℝ) by linarith)

/-- Positive witness: whenever `∀ᶠ n, j < pDim n`, the canonical sorted eigenbasis sequence
`spikedTopEigenvector` satisfies `IsAsymptoticUnitEigenvectorSeq`. -/
theorem isAsymptoticUnitEigenvectorSeq_eigenvectorBasis {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {pDim : ℕ → ℕ}
    (Q : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ)
    (hQ : ∀ n, ∀ ω, (Q n ω).IsHermitian) {j : ℕ} (hj : ∀ᶠ n in atTop, j < pDim n) :
    IsAsymptoticUnitEigenvectorSeq P Q hQ j
      (fun n ω ↦ spikedTopEigenvector (Q n ω) (hQ n ω) j) :=
  Eventually.of_forall fun ω ↦ hj.mono fun n hn ↦
    ⟨hn, norm_spikedTopEigenvector (hQ n ω) hn,
      toEuclideanLin_spikedTopEigenvector (hQ n ω) hn⟩

/-- **Sharpness counterexample 1**: on any probability space, the identically zero vector sequence
fails `IsAsymptoticUnitEigenvectorSeq`. -/
theorem not_isAsymptoticUnitEigenvectorSeq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {pDim : ℕ → ℕ}
    (Q : ∀ n, Ω → Matrix (Fin (pDim n)) (Fin (pDim n)) ℂ)
    (hQ : ∀ n, ∀ ω, (Q n ω).IsHermitian) (j : ℕ) :
    ¬ IsAsymptoticUnitEigenvectorSeq P Q hQ j (fun _ _ ↦ 0) := by
  intro h
  have hfalse : ∀ᵐ _ : Ω ∂P, False := by
    filter_upwards [h] with ω hω
    obtain ⟨n, _, hnorm, _⟩ := hω.exists
    simp at hnorm
  have huniv : P Set.univ = 0 := by simpa using ae_iff.mp hfalse
  exact one_ne_zero (measure_univ (μ := P) ▸ huniv)

/-- For `u, v : EuclideanSpace ℂ (Fin p)`, `‖star v.ofLp ⬝ᵥ u.ofLp‖` equals `‖⟪u, v⟫‖`. -/
theorem norm_star_dotProduct_eq_norm_inner {p : ℕ} (u v : EuclideanSpace ℂ (Fin p)) :
    ‖star v.ofLp ⬝ᵥ u.ofLp‖ = ‖⟪u, v⟫_ℂ‖ := by
  have hst : star (star v.ofLp ⬝ᵥ u.ofLp) = ⟪u, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_dotProduct, star_star, dotProduct_comm]
  rw [← norm_star, hst]

private lemma sum_norm_sq_eq_one_of_norm_eq_one {p : ℕ} {u : EuclideanSpace ℂ (Fin p)}
    (hu : ‖u‖ = 1) : ∑ i, ‖u.ofLp i‖ ^ 2 = 1 := by
  simpa [hu] using (EuclideanSpace.norm_sq_eq u).symm

/-- **Base case 2 (exact finite-sample Frobenius excess-loss identity)**: for any unit vectors
`u, v : EuclideanSpace ℂ (Fin p)` and any `θ, η : ℝ`, the excess squared Frobenius loss of
`spikedCovariance 1 (η - 1) u.ofLp` over the finite-sample oracle shrinker
`η_* = gavishDonohoOracleShrinker θ (‖⟪u, v⟫_ℂ‖ ^ 2)` equals `(η - η_*) ^ 2`. -/
theorem gavishDonoho_excessLoss_eq_sq {p : ℕ} {u v : EuclideanSpace ℂ (Fin p)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (θ η : ℝ) :
    ‖Matrix.spikedCovariance 1 (η - 1) u.ofLp - Matrix.spikedCovariance 1 θ v.ofLp‖ ^ 2 -
      ‖Matrix.spikedCovariance 1
          (gavishDonohoOracleShrinker θ (‖⟪u, v⟫_ℂ‖ ^ 2) - 1) u.ofLp -
        Matrix.spikedCovariance 1 θ v.ofLp‖ ^ 2 =
      (η - gavishDonohoOracleShrinker θ (‖⟪u, v⟫_ℂ‖ ^ 2)) ^ 2 := by
  have hu' := sum_norm_sq_eq_one_of_norm_eq_one hu
  have hv' := sum_norm_sq_eq_one_of_norm_eq_one hv
  rw [Matrix.frobenius_norm_sq_spikedCovariance_sub hu' hv' θ (η - 1),
    Matrix.frobenius_norm_sq_spikedCovariance_sub hu' hv' θ
      (gavishDonohoOracleShrinker θ (‖⟪u, v⟫_ℂ‖ ^ 2) - 1),
    norm_star_dotProduct_eq_norm_inner, gavishDonohoOracleShrinker_def]
  ring

/-- For unit vectors `u, v : EuclideanSpace ℂ (Fin p)` and `0 ≤ θ`, the infimum over `η ≥ 1`
of `‖spikedCovariance 1 (η - 1) u.ofLp - spikedCovariance 1 θ v.ofLp‖ ^ 2` is attained at
`gavishDonohoOracleShrinker θ (‖⟪u, v⟫_ℂ‖ ^ 2)`. -/
theorem sInf_frobenius_norm_sq_spikedCovariance_sub_Ici {p : ℕ} {u v : EuclideanSpace ℂ (Fin p)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    sInf ((fun η : ℝ ↦
        ‖Matrix.spikedCovariance 1 (η - 1) u.ofLp -
          Matrix.spikedCovariance 1 θ v.ofLp‖ ^ 2) '' Set.Ici 1) =
      ‖Matrix.spikedCovariance 1
          (gavishDonohoOracleShrinker θ (‖⟪u, v⟫_ℂ‖ ^ 2) - 1) u.ofLp -
        Matrix.spikedCovariance 1 θ v.ofLp‖ ^ 2 := by
  set f : ℝ → ℝ := fun η ↦
    ‖Matrix.spikedCovariance 1 (η - 1) u.ofLp - Matrix.spikedCovariance 1 θ v.ofLp‖ ^ 2
  set η₀ : ℝ := gavishDonohoOracleShrinker θ (‖⟪u, v⟫_ℂ‖ ^ 2)
  have hη₀_mem : η₀ ∈ Set.Ici (1 : ℝ) := by
    rw [Set.mem_Ici, show η₀ = 1 + θ * ‖⟪u, v⟫_ℂ‖ ^ 2 from
      gavishDonohoOracleShrinker_def _ _]
    linarith [mul_nonneg hθ (sq_nonneg ‖⟪u, v⟫_ℂ‖)]
  have hmin : ∀ η : ℝ, f η₀ ≤ f η := fun η ↦ by
    have hsq := gavishDonoho_excessLoss_eq_sq hu hv θ η
    dsimp only [f, η₀]; linarith [sq_nonneg (η - η₀)]
  have hbdd : BddBelow (f '' Set.Ici 1) :=
    ⟨f η₀, by rintro _ ⟨η, _, rfl⟩; exact hmin η⟩
  exact le_antisymm (csInf_le hbdd ⟨η₀, hη₀_mem, rfl⟩)
    (le_csInf ⟨f η₀, η₀, hη₀_mem, rfl⟩ (by rintro _ ⟨η, _, rfl⟩; exact hmin η))

end ProbabilityTheory
