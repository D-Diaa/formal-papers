module

public import PaperLib.Analysis.InnerProductSpace.Pseudofermion.Basic

/-!
# Concrete 2 × 2 Complex Matrix and Nilpotency Separation Witnesses

Explicit matrix realizations and counterexamples on `EuclideanSpace ℂ (Fin 2)` complementing
`PaperLib.Analysis.InnerProductSpace.Pseudofermion.Basic`:

* `PaperLib.ContinuousLinearMap.matFinTwo`: `2 × 2` complex matrix operator builder with
  `@[simp]` addition, composition, adjoint, and entrywise equality API.
* `PaperLib.ContinuousLinearMap.bagarelloLeft`, `PaperLib.ContinuousLinearMap.bagarelloRight`:
  Bagarello's non-Hermitian `2 × 2` family (`a_γ = [[γ, 1], [-γ², -γ]]`, `b = [[0, 0], [1, 0]]`),
  proving `IsPseudofermion` for all `γ : ℂ`, `IsFermionCAR (bagarelloLeft γ) ↔ γ = 0`,
  `IsSelfAdjoint (b ∘L a_γ) ↔ γ = 0`, explicit frame operators `S_φ, S_Ψ`, and closed-form
  `CFC.sqrt` / `invSqrt` / CAR matrix at `γ = (3 / 2) * Complex.I`.
* `PaperLib.ContinuousLinearMap.exists_anticomm_not_nilpotent_finTwo` and
  `PaperLib.ContinuousLinearMap.exists_anticomm_left_nilpotent_right_nonnilpotent_finTwo`:
  separation witnesses showing that `a ∘L b + b ∘L a = 1` does not yield `IsPseudofermion` or
  vacua without both `a ∘L a = 0` and `b ∘L b = 0`.

## Main declarations

* `PaperLib.ContinuousLinearMap.matFinTwo`
* `PaperLib.ContinuousLinearMap.bagarelloLeft`, `PaperLib.ContinuousLinearMap.bagarelloRight`,
  `PaperLib.ContinuousLinearMap.isPseudofermion_bagarello`,
  `PaperLib.ContinuousLinearMap.isFermionCAR_bagarelloLeft_iff`,
  `PaperLib.ContinuousLinearMap.bagarelloRight_eq_adjoint_iff`,
  `PaperLib.ContinuousLinearMap.isSelfAdjoint_bagarelloNumber_iff`,
  `PaperLib.ContinuousLinearMap.isFermionCAR_bagarello_similarity`,
  `PaperLib.ContinuousLinearMap.cfcSqrt_frameOpOfPair_bagarello_threeHalvesI`,
  `PaperLib.ContinuousLinearMap.invSqrt_frameOpOfPair_bagarello_threeHalvesI`,
  `PaperLib.ContinuousLinearMap.car_bagarello_threeHalvesI_eq`
* `PaperLib.ContinuousLinearMap.exists_anticomm_not_nilpotent_finTwo`,
  `PaperLib.ContinuousLinearMap.exists_anticomm_left_nilpotent_right_nonnilpotent_finTwo`

## References

* Fabio Bagarello, *Linear pseudo-fermions*, J. Phys. A 45 (2012), no. 44, 444002,
  DOI `10.1088/1751-8113/45/44/444002`.
* Fabio Bagarello and Francesco Gargano, *Model pseudofermionic systems: Connections with
  exceptional points*, Phys. Rev. A 89 (2014), no. 3, 032113,
  DOI `10.1103/PhysRevA.89.032113`.
* Fabio Bagarello, *Pseudo-Bosons and Their Coherent States*, Springer, 2022,
  DOI `10.1007/978-3-030-94999-0`.
* Ole Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser Boston, 2003,
  DOI `10.1007/978-0-8176-8224-8`.
-/

public section
noncomputable section

open scoped InnerProductSpace InnerProduct ComplexConjugate

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-- Bounded linear operator on `EuclideanSpace ℂ (Fin 2)` represented by the `2 × 2` matrix
`[[a₀₀, a₀₁], [a₁₀, a₁₁]]`. -/
def matFinTwo (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![a₀₀ * x 0 + a₀₁ * x 1, a₁₀ * x 0 + a₁₁ * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional equation for `PaperLib.ContinuousLinearMap.matFinTwo`. -/
theorem matFinTwo_def (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    matFinTwo a₀₀ a₀₁ a₁₀ a₁₁ =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 ![a₀₀ * x 0 + a₀₁ * x 1, a₁₀ * x 0 + a₁₁ * x 1]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } := by rfl

/-- Evaluation of `matFinTwo` on `x : EuclideanSpace ℂ (Fin 2)`. -/
@[simp, grind =]
theorem matFinTwo_apply (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    matFinTwo a₀₀ a₀₁ a₁₀ a₁₁ x =
      WithLp.toLp 2 ![a₀₀ * x 0 + a₀₁ * x 1, a₁₀ * x 0 + a₁₁ * x 1] := by rfl

/-- Identity matrix `matFinTwo 1 0 0 1 = 1`. -/
@[simp]
theorem matFinTwo_one : matFinTwo 1 0 0 1 = 1 := by
  ext x i
  fin_cases i <;> simp

/-- Zero matrix `matFinTwo 0 0 0 0 = 0`. -/
@[simp]
theorem matFinTwo_zero : matFinTwo 0 0 0 0 = 0 := by
  ext x i
  fin_cases i <;> simp

/-- Matrix addition for `matFinTwo`. -/
@[simp]
theorem matFinTwo_add (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℂ) :
    matFinTwo a₀₀ a₀₁ a₁₀ a₁₁ + matFinTwo b₀₀ b₀₁ b₁₀ b₁₁ =
      matFinTwo (a₀₀ + b₀₀) (a₀₁ + b₀₁) (a₁₀ + b₁₀) (a₁₁ + b₁₁) := by
  ext x i
  fin_cases i <;> simp <;> ring

/-- Matrix multiplication for `matFinTwo`. -/
@[simp]
theorem matFinTwo_comp (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℂ) :
    matFinTwo a₀₀ a₀₁ a₁₀ a₁₁ ∘L matFinTwo b₀₀ b₀₁ b₁₀ b₁₁ =
      matFinTwo (a₀₀ * b₀₀ + a₀₁ * b₁₀) (a₀₀ * b₀₁ + a₀₁ * b₁₁)
        (a₁₀ * b₀₀ + a₁₁ * b₁₀) (a₁₀ * b₀₁ + a₁₁ * b₁₁) := by
  ext x i
  fin_cases i <;> simp <;> ring

/-- Conjugate transpose formula for `matFinTwo`. -/
@[simp]
theorem matFinTwo_adjoint (a₀₀ a₀₁ a₁₀ a₁₁ : ℂ) :
    (matFinTwo a₀₀ a₀₁ a₁₀ a₁₁).adjoint =
      matFinTwo (conj a₀₀) (conj a₁₀) (conj a₀₁) (conj a₁₁) := by
  rw [eq_comm, eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, matFinTwo_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, starRingEnd_self_apply]
  ring

/-- Equality of `matFinTwo` operators reduces to entrywise equality. -/
theorem matFinTwo_eq_iff {a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℂ} :
    matFinTwo a₀₀ a₀₁ a₁₀ a₁₁ = matFinTwo b₀₀ b₀₁ b₁₀ b₁₁ ↔
      a₀₀ = b₀₀ ∧ a₀₁ = b₀₁ ∧ a₁₀ = b₁₀ ∧ a₁₁ = b₁₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨h00, h01, h10, h11⟩ ↦ by subst h00 h01 h10 h11; rfl⟩
  have he0 := congrArg (· (WithLp.toLp 2 ![1, 0])) h
  have he1 := congrArg (· (WithLp.toLp 2 ![0, 1])) h
  have h00 := congrArg (· 0) he0
  have h10 := congrArg (· 1) he0
  have h01 := congrArg (· 0) he1
  have h11 := congrArg (· 1) he1
  simp only [matFinTwo_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add] at h00 h10 h01 h11
  exact ⟨h00, h01, h10, h11⟩

private lemma matFinTwo_pureImagOffDiag_nonneg (a c d : ℝ) (ha : |c| ≤ a) (hd : |c| ≤ d) :
    (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
      matFinTwo (a : ℂ) ((c : ℂ) * Complex.I) (-((c : ℂ) * Complex.I)) (d : ℂ) := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isSelfAdjoint_iff', matFinTwo_adjoint, matFinTwo_eq_iff]
    simp [Complex.conj_ofReal]
  · rw [reApplyInnerSelf_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [matFinTwo_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    change 0 ≤ Complex.re _ + Complex.re _
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    ring_nf
    rcases le_total 0 c with hc | hc
    · have hca : c ≤ a := (abs_of_nonneg hc) ▸ ha
      have hcd : c ≤ d := (abs_of_nonneg hc) ▸ hd
      nlinarith [sq_nonneg ((x 0).re - (x 1).im), sq_nonneg ((x 0).im + (x 1).re),
        sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im]
    · have hca : -c ≤ a := (abs_of_nonpos hc) ▸ ha
      have hcd : -c ≤ d := (abs_of_nonpos hc) ▸ hd
      nlinarith [sq_nonneg ((x 0).re + (x 1).im), sq_nonneg ((x 0).im - (x 1).re),
        sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im]

/-- Bagarello's parametric non-Hermitian pseudofermionic lowering operator
`a_γ = [[γ, 1], [-γ², -γ]]` on `EuclideanSpace ℂ (Fin 2)`. -/
def bagarelloLeft (γ : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  matFinTwo γ 1 (-(γ ^ 2)) (-γ)

/-- Bagarello's raising operator `b = [[0, 0], [1, 0]]` on `EuclideanSpace ℂ (Fin 2)`. -/
def bagarelloRight : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  matFinTwo 0 0 1 0

/-- Ground state `φ₀(γ) = (1, -γ)` for `(bagarelloLeft γ, bagarelloRight)`. -/
def bagarelloPhiZero (γ : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, -γ]

/-- Excited state `φ₁ = (0, 1)` for `(bagarelloLeft γ, bagarelloRight)`. -/
def bagarelloPhiOne : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- Dual ground state `Ψ₀ = (1, 0)` for `(bagarelloLeft γ, bagarelloRight)`. -/
def bagarelloPsiZero : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Dual excited state `Ψ₁(γ) = (conj γ, 1)` for `(bagarelloLeft γ, bagarelloRight)`. -/
def bagarelloPsiOne (γ : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![conj γ, 1]

/-- Bagarello's parametric pair `(bagarelloLeft γ, bagarelloRight)` is pseudofermionic for
every complex parameter `γ : ℂ`. -/
theorem isPseudofermion_bagarello (γ : ℂ) :
    IsPseudofermion (bagarelloLeft γ) bagarelloRight := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bagarelloLeft, bagarelloRight, matFinTwo_comp, matFinTwo_add]
    rw [← matFinTwo_one, matFinTwo_eq_iff]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · simp only [bagarelloLeft, matFinTwo_comp]
    rw [← matFinTwo_zero, matFinTwo_eq_iff]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · simp [bagarelloRight]

/-- `bagarelloLeft γ` is a genuine CAR operator if and only if `γ = 0`. -/
theorem isFermionCAR_bagarelloLeft_iff (γ : ℂ) : IsFermionCAR (bagarelloLeft γ) ↔ γ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.anticomm
    simp only [bagarelloLeft, matFinTwo_adjoint, matFinTwo_comp, matFinTwo_add,
      ← matFinTwo_one, matFinTwo_eq_iff] at h1
    have h00 := h1.1
    have hns : (γ * conj γ : ℂ) = (Complex.normSq γ : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsq : conj (-γ ^ 2) * (-γ ^ 2) = ((Complex.normSq γ ^ 2 : ℝ) : ℂ) := by
      calc conj (-γ ^ 2) * (-γ ^ 2) = (γ * conj γ) ^ 2 := by
            simp only [map_neg, map_pow]; ring
        _ = ((Complex.normSq γ ^ 2 : ℝ) : ℂ) := by rw [hns]; push_cast; ring
    have h00' : (Complex.normSq γ : ℂ) + 1 +
        ((Complex.normSq γ : ℂ) + ((Complex.normSq γ ^ 2 : ℝ) : ℂ)) = 1 := by
      simpa only [map_one, mul_one, mul_comm (conj γ) γ, hns, hsq] using h00
    have hre := congrArg Complex.re h00'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    have h0 : Complex.normSq γ = 0 := by nlinarith [Complex.normSq_nonneg γ]
    exact Complex.normSq_eq_zero.mp h0
  · subst h
    simp [isFermionCAR_iff, bagarelloLeft]

/-- `bagarelloRight` equals `(bagarelloLeft γ)†` if and only if `γ = 0`. -/
theorem bagarelloRight_eq_adjoint_iff (γ : ℂ) :
    bagarelloRight = (bagarelloLeft γ).adjoint ↔ γ = 0 := by
  simp only [bagarelloRight, bagarelloLeft, matFinTwo_adjoint, matFinTwo_eq_iff]
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  exact (map_eq_zero (starRingEnd ℂ)).mp h.symm

/-- The number operator `bagarelloRight ∘L bagarelloLeft γ` is self-adjoint if and only if
`γ = 0`. -/
theorem isSelfAdjoint_bagarelloNumber_iff (γ : ℂ) :
    IsSelfAdjoint (bagarelloRight ∘L bagarelloLeft γ) ↔ γ = 0 := by
  rw [isSelfAdjoint_iff']
  simp only [bagarelloRight, bagarelloLeft, matFinTwo_comp, matFinTwo_adjoint, matFinTwo_eq_iff]
  simp only [zero_mul, add_zero, one_mul, map_zero, map_one, and_true, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ by simp [h]⟩

/-- `bagarelloLeft γ` annihilates `bagarelloPhiZero γ`. -/
@[simp]
theorem bagarelloLeft_apply_phiZero (γ : ℂ) : bagarelloLeft γ (bagarelloPhiZero γ) = 0 := by
  ext i
  fin_cases i
  · simp [bagarelloLeft, bagarelloPhiZero]
  · simp [bagarelloLeft, bagarelloPhiZero]; ring

/-- `(bagarelloRight)†` annihilates `bagarelloPsiZero`. -/
@[simp]
theorem bagarelloRight_adjoint_apply_psiZero :
    bagarelloRight.adjoint bagarelloPsiZero = 0 := by
  ext i
  fin_cases i <;> simp [bagarelloRight, bagarelloPsiZero]

/-- Biorthogonal normalization `⟪bagarelloPhiZero γ, bagarelloPsiZero⟫_ℂ = 1`. -/
@[simp]
theorem inner_bagarelloPhiZero_psiZero (γ : ℂ) :
    ⟪bagarelloPhiZero γ, bagarelloPsiZero⟫_ℂ = 1 := by
  simp [bagarelloPhiZero, bagarelloPsiZero, PiLp.inner_apply, Fin.sum_univ_two]

/-- Ladder relation `bagarelloRight (bagarelloPhiZero γ) = bagarelloPhiOne`. -/
@[simp]
theorem bagarelloRight_apply_phiZero (γ : ℂ) :
    bagarelloRight (bagarelloPhiZero γ) = bagarelloPhiOne := by
  ext i
  fin_cases i <;> simp [bagarelloRight, bagarelloPhiZero, bagarelloPhiOne]

/-- Dual ladder relation `(bagarelloLeft γ)† bagarelloPsiZero = bagarelloPsiOne γ`. -/
@[simp]
theorem bagarelloLeft_adjoint_apply_psiZero (γ : ℂ) :
    (bagarelloLeft γ).adjoint bagarelloPsiZero = bagarelloPsiOne γ := by
  ext i
  fin_cases i <;> simp [bagarelloLeft, bagarelloPsiZero, bagarelloPsiOne]

/-- Explicit matrix of `S_φ = frameOpOfPair ![bagarelloPhiZero γ, bagarelloPhiOne]`. -/
theorem frameOpOfPair_bagarelloPhi (γ : ℂ) :
    (frameOpOfPair ![bagarelloPhiZero γ, bagarelloPhiOne] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      matFinTwo 1 (-conj γ) (-γ) (1 + (Complex.normSq γ : ℂ)) := by
  ext x i
  fin_cases i
  · simp [bagarelloPhiZero, bagarelloPhiOne, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · simp only [frameOpOfPair_apply_eq_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, bagarelloPhiZero, bagarelloPhiOne,
      PiLp.toLp_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, matFinTwo_apply]
    have hns : (-γ) * conj (-γ) = (Complex.normSq γ : ℂ) := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (x 0 * conj 1 + x 1 * conj (-γ)) * (-γ) + (x 0 * conj 0 + x 1 * conj 1) * 1
        = -γ * x 0 + (1 + (-γ) * conj (-γ)) * x 1 := by simp only [map_one, map_zero]; ring
      _ = -γ * x 0 + (1 + (Complex.normSq γ : ℂ)) * x 1 := by rw [hns]

/-- Explicit matrix of `S_Ψ = frameOpOfPair ![bagarelloPsiZero, bagarelloPsiOne γ]`. -/
theorem frameOpOfPair_bagarelloPsi (γ : ℂ) :
    (frameOpOfPair ![bagarelloPsiZero, bagarelloPsiOne γ] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      matFinTwo (1 + (Complex.normSq γ : ℂ)) (conj γ) γ 1 := by
  ext x i
  fin_cases i
  · simp only [frameOpOfPair_apply_eq_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, bagarelloPsiZero, bagarelloPsiOne,
      PiLp.toLp_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, matFinTwo_apply,
      starRingEnd_self_apply]
    have hns : γ * conj γ = (Complex.normSq γ : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (x 0 * conj 1 + x 1 * conj 0) * 1 + (x 0 * γ + x 1 * conj 1) * conj γ
        = (1 + γ * conj γ) * x 0 + conj γ * x 1 := by simp only [map_one, map_zero]; ring
      _ = (1 + (Complex.normSq γ : ℂ)) * x 0 + conj γ * x 1 := by rw [hns]
  · simp [bagarelloPsiZero, bagarelloPsiOne, PiLp.inner_apply, Fin.sum_univ_two]
    ring

/-- Bagarello's similarity theorem applied to the concrete parametric family `(bagarelloLeft γ,
bagarelloRight)`: `invSqrt S_φ ∘L bagarelloLeft γ ∘L CFC.sqrt S_φ` is a CAR operator for every
`γ : ℂ`. -/
theorem isFermionCAR_bagarello_similarity (γ : ℂ) :
    IsFermionCAR
      (invSqrt (frameOpOfPair ![bagarelloPhiZero γ, bagarelloPhiOne] :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
        bagarelloLeft γ ∘L
        CFC.sqrt (frameOpOfPair ![bagarelloPhiZero γ, bagarelloPhiOne] :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
  simpa using (isPseudofermion_bagarello γ).isFermionCAR_similarity
    (bagarelloLeft_apply_phiZero γ) bagarelloRight_adjoint_apply_psiZero
    (inner_bagarelloPhiZero_psiZero γ) hdim

/-- Closed-form positive square root `T = [[4/5, (3/5)i], [-(3/5)i, 17/10]]` at `γ = (3/2)i`. -/
def bagarelloSqrtExample : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  matFinTwo (4 / 5) (3 / 5 * Complex.I) (-(3 / 5 * Complex.I)) (17 / 10)

/-- Closed-form inverse square root `T⁻¹ = [[17/10, -(3/5)i], [(3/5)i, 4/5]]` at `γ = (3/2)i`. -/
def bagarelloInvSqrtExample : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  matFinTwo (17 / 10) (-(3 / 5 * Complex.I)) (3 / 5 * Complex.I) (4 / 5)

private lemma bagarelloSqrtExample_nonneg : (0 : _ →L[ℂ] _) ≤ bagarelloSqrtExample := by
  simpa [bagarelloSqrtExample] using
    matFinTwo_pureImagOffDiag_nonneg (4 / 5) (3 / 5) (17 / 10) (by norm_num) (by norm_num)

private lemma bagarelloInvSqrtExample_nonneg : (0 : _ →L[ℂ] _) ≤ bagarelloInvSqrtExample := by
  simpa [bagarelloInvSqrtExample] using
    matFinTwo_pureImagOffDiag_nonneg (17 / 10) (-(3 / 5)) (4 / 5) (by norm_num) (by norm_num)

private lemma frameOpOfPair_bagarelloPhi_threeHalvesI :
    (frameOpOfPair ![bagarelloPhiZero (3 / 2 * Complex.I), bagarelloPhiOne] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      matFinTwo 1 (3 / 2 * Complex.I) (-(3 / 2 * Complex.I)) (13 / 4) := by
  rw [frameOpOfPair_bagarelloPhi]
  have hconj : conj ((3 / 2 : ℂ) * Complex.I) = -(3 / 2 * Complex.I) := by
    rw [map_mul, Complex.conj_I, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      Complex.conj_ofReal]
    ring
  have hns : Complex.normSq ((3 / 2 : ℂ) * Complex.I) = 9 / 4 := by
    rw [Complex.normSq_mul, Complex.normSq_I, mul_one]
    norm_num [Complex.normSq]
  rw [hconj, hns, matFinTwo_eq_iff]
  exact ⟨rfl, by ring, rfl, by norm_num⟩

/-- Closed-form calculation of `CFC.sqrt S_φ` at `γ = (3 / 2) * I`. -/
theorem cfcSqrt_frameOpOfPair_bagarello_threeHalvesI :
    CFC.sqrt (frameOpOfPair ![bagarelloPhiZero (3 / 2 * Complex.I), bagarelloPhiOne] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      bagarelloSqrtExample := by
  have hS0 : (0 : _ →L[ℂ] _) ≤
      (frameOpOfPair ![bagarelloPhiZero (3 / 2 * Complex.I), bagarelloPhiOne] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := frameOpOfPair_nonneg _
  rw [frameOpOfPair_bagarelloPhi_threeHalvesI] at hS0 ⊢
  rw [eq_comm, eq_cfcSqrt_iff hS0]
  refine ⟨bagarelloSqrtExample_nonneg, ?_⟩
  simp only [bagarelloSqrtExample, matFinTwo_comp, matFinTwo_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Closed-form calculation of `invSqrt S_φ` at `γ = (3 / 2) * I`. -/
theorem invSqrt_frameOpOfPair_bagarello_threeHalvesI :
    invSqrt (frameOpOfPair ![bagarelloPhiZero (3 / 2 * Complex.I), bagarelloPhiOne] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      bagarelloInvSqrtExample := by
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by simp
  have hS := (isPseudofermion_bagarello (3 / 2 * Complex.I)).isStrictlyPositive_frameOpOfPair_phi
    (bagarelloLeft_apply_phiZero _) bagarelloRight_adjoint_apply_psiZero
    (inner_bagarelloPhiZero_psiZero _) hdim
  rw [bagarelloRight_apply_phiZero] at hS
  symm
  rw [eq_invSqrt_iff hS]
  refine ⟨bagarelloInvSqrtExample_nonneg, ?_⟩
  rw [frameOpOfPair_bagarelloPhi_threeHalvesI]
  simp only [bagarelloInvSqrtExample, matFinTwo_comp, ← matFinTwo_one, matFinTwo_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Explicit matrix of the Bagarello CAR conjugate at `γ = (3 / 2) * I`:
`c = [[(12/25)i, 16/25], [9/25, -(12/25)i]]`. -/
theorem car_bagarello_threeHalvesI_eq :
    invSqrt (frameOpOfPair ![bagarelloPhiZero (3 / 2 * Complex.I), bagarelloPhiOne] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
      bagarelloLeft (3 / 2 * Complex.I) ∘L
      CFC.sqrt (frameOpOfPair ![bagarelloPhiZero (3 / 2 * Complex.I), bagarelloPhiOne] :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      matFinTwo (12 / 25 * Complex.I) (16 / 25) (9 / 25) (-(12 / 25 * Complex.I)) := by
  rw [invSqrt_frameOpOfPair_bagarello_threeHalvesI, cfcSqrt_frameOpOfPair_bagarello_threeHalvesI]
  simp only [bagarelloInvSqrtExample, bagarelloLeft, bagarelloSqrtExample, matFinTwo_comp,
    matFinTwo_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Separation witness (both operators non-nilpotent)**: on `EuclideanSpace ℂ (Fin 2)`, the
operators `a = 1` and `b = (2⁻¹ : ℂ) • 1` satisfy `a ∘L b + b ∘L a = 1`, yet `a ∘L a ≠ 0`,
`b ∘L b ≠ 0`, `¬ IsPseudofermion a b`, and both `a` and `b†` have trivial kernel (no nonzero
vacua exist). -/
theorem exists_anticomm_not_nilpotent_finTwo :
    ∃ a b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      a ∘L b + b ∘L a = 1 ∧ a ∘L a ≠ 0 ∧ b ∘L b ≠ 0 ∧ ¬ IsPseudofermion a b ∧
      LinearMap.ker a.toLinearMap = ⊥ ∧ LinearMap.ker b.adjoint.toLinearMap = ⊥ := by
  let a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2⁻¹ : ℂ) • 1
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x i
    simp [a, b]
    ring
  · dsimp [a]
    rw [← mul_def, one_mul]
    exact one_ne_zero
  · intro h
    have h0 := congrArg (· (WithLp.toLp 2 ![1, 0])) h
    have h00 := congrArg (· 0) h0
    norm_num [b] at h00
  · intro hp
    have h1 : a ∘L a = 0 := hp.comp_self_left
    dsimp [a] at h1
    rw [← mul_def, one_mul] at h1
    exact one_ne_zero h1
  · rw [Submodule.eq_bot_iff]
    intro x hx
    simpa [a] using hx
  · rw [Submodule.eq_bot_iff]
    intro x hx
    have hbadj : b.adjoint = (2⁻¹ : ℂ) • (1 : _ →L[ℂ] _) := by
      rw [show b = (2⁻¹ : ℂ) • (1 : _ →L[ℂ] _) from rfl, map_smulₛₗ, adjoint_one,
        map_inv₀, map_ofNat]
    rw [LinearMap.mem_ker, coe_coe, hbadj, smul_apply, one_apply_eq_self, smul_eq_zero] at hx
    exact hx.resolve_left (by norm_num)

/-- **Separation witness (single nilpotency condition insufficient)**: on
`EuclideanSpace ℂ (Fin 2)`, `a = [[0, 1], [0, 0]]` and `b = [[0, 1], [1, 0]]` satisfy
`a ∘L b + b ∘L a = 1` and `a ∘L a = 0`, yet `b ∘L b ≠ 0`, `¬ IsPseudofermion a b`, and `b†` has
trivial kernel (no nonzero dual vacuum exists). -/
theorem exists_anticomm_left_nilpotent_right_nonnilpotent_finTwo :
    ∃ a b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      a ∘L b + b ∘L a = 1 ∧ a ∘L a = 0 ∧ b ∘L b ≠ 0 ∧ ¬ IsPseudofermion a b ∧
      LinearMap.ker b.adjoint.toLinearMap = ⊥ := by
  let a := matFinTwo 0 1 0 0
  let b := matFinTwo 0 1 1 0
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a, b]
  · simp [a]
  · intro h
    have h1 := h
    simp only [b, matFinTwo_comp, ← matFinTwo_zero, matFinTwo_eq_iff] at h1
    norm_num at h1
  · intro hp
    have h1 := hp.comp_self_right
    simp only [b, matFinTwo_comp, ← matFinTwo_zero, matFinTwo_eq_iff] at h1
    norm_num at h1
  · rw [Submodule.eq_bot_iff]
    intro x hx
    have hbadj : b.adjoint = b := by simp [b]
    rw [LinearMap.mem_ker, coe_coe, hbadj] at hx
    ext i
    fin_cases i
    · have h1 := congrArg (· 1) hx
      simpa [b] using h1
    · have h0 := congrArg (· 0) hx
      simpa [b] using h0

end PaperLib.ContinuousLinearMap
