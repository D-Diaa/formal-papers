module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Square-Root-Free Thornton–Bierman UD Covariance Updates

Square-root-free $U D U^\top$ covariance factorization algorithms for discrete-time linear
state-space filtering: Thornton's backward modified weighted Gram–Schmidt (MWGS) time update and
Bierman's forward scalar measurement update. Both recursions use only rational field arithmetic,
preserve upper unitriangularity (`Matrix.IsUpperUnitriangular`) over arbitrary fields, preserve
strict diagonal positivity over linearly ordered fields, and bridge directly to
`ProbabilityTheory.kalmanTimeUpdateCov`, `ProbabilityTheory.kalmanInnovCov`,
`ProbabilityTheory.kalmanFilterGain`, and `ProbabilityTheory.kalmanMeasUpdateCov`.

## Main declarations

- `ProbabilityTheory.borderUpperRight`, `ProbabilityTheory.thorntonPivotScalar`,
  `ProbabilityTheory.thorntonOffDiagCol`, `ProbabilityTheory.thorntonDeflate`,
  `ProbabilityTheory.thorntonMWGS`, `ProbabilityTheory.thorntonTimeUpdateGen`,
  `ProbabilityTheory.thorntonTimeUpdateWeights`: bordered upper-triangular matrix, Thornton's
  backward MWGS UD recursion, and stacked time-update pre-array.
- `ProbabilityTheory.eq_of_isUpperUnitriangular_mul_diagonal_mul_transpose_eq`,
  `ProbabilityTheory.posDef_mul_diagonal_mul_transpose_iff`,
  `ProbabilityTheory.thorntonMWGS_mul_diagonal_mul_transpose`,
  `ProbabilityTheory.thorntonMWGS_pos_and_eq_of_dotProduct_mulVec_pos`: global uniqueness,
  `PosDef` characterization, exact weighted Gram reconstruction, and ordered-field positivity.
- `ProbabilityTheory.biermanCarry`, `ProbabilityTheory.biermanScalarUpdate`,
  `ProbabilityTheory.isUpperUnitriangular_biermanScalarUpdate`,
  `ProbabilityTheory.biermanScalarUpdate_gain_eq`,
  `ProbabilityTheory.biermanScalarUpdate_mul_diagonal_mul_transpose`,
  `ProbabilityTheory.biermanScalarUpdate_diag_pos`: Bierman forward carry, scalar UD update,
  unipotent triangularity, rank-one covariance identity, and strict positivity preservation.
- `ProbabilityTheory.thorntonMWGS_kalmanTimeUpdateCov`,
  `ProbabilityTheory.biermanScalarUpdate_kalmanMeasUpdateCov`,
  `ProbabilityTheory.biermanScalarUpdate_kalmanMeasUpdateCov_fin_one`,
  `ProbabilityTheory.thorntonBierman_coupled_two_state_example`: bridges to `kalmanTimeUpdateCov`,
  `kalmanInnovCov`, `kalmanFilterGain`, `kalmanMeasUpdateCov`, and coupled two-state example.
-/

public section

open Matrix

namespace ProbabilityTheory

/-! ### Bordered Upper-Triangular Helper and Thornton MWGS Definitions -/

section BorderedMatrix
variable {R : Type*} [Zero R] {m : ℕ}
/-- Right-column bordered $(m + 1) \times (m + 1)$ matrix $B(U, u, \delta)$ with leading
$m \times m$ block $U$, top-right column $u$, bottom-left zero row, and bottom-right corner
$\delta$. -/
@[expose]
def borderUpperRight (U : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (δ : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun i j ↦ Fin.lastCases (Fin.lastCases δ (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ U i' j') j) i
section BorderedMatrixAPI
variable (U : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (δ : R)
/-- Definitional unfolding of `borderUpperRight U u δ`. -/
lemma borderUpperRight_def : borderUpperRight U u δ = fun i j ↦
    Fin.lastCases (Fin.lastCases δ (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ U i' j') j) i := rfl

@[simp, grind =] lemma borderUpperRight_castSucc_castSucc (i j : Fin m) :
    borderUpperRight U u δ i.castSucc j.castSucc = U i j := by simp [borderUpperRight_def]

@[simp, grind =] lemma borderUpperRight_castSucc_last (i : Fin m) :
    borderUpperRight U u δ i.castSucc (Fin.last m) = u i := by simp [borderUpperRight_def]

@[simp, grind =] lemma borderUpperRight_last_castSucc (j : Fin m) :
    borderUpperRight U u δ (Fin.last m) j.castSucc = 0 := by simp [borderUpperRight_def]

@[simp, grind =] lemma borderUpperRight_last_last :
    borderUpperRight U u δ (Fin.last m) (Fin.last m) = δ := by simp [borderUpperRight_def]
end BorderedMatrixAPI
/-- Right-column bordering with bottom-right entry $1$ preserves upper unitriangularity. -/
theorem isUpperUnitriangular_borderUpperRight [One R] {U : Matrix (Fin m) (Fin m) R}
    (hU : U.IsUpperUnitriangular) (u : Fin m → R) :
    (borderUpperRight U u 1).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · change j < i at hji; revert hji
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (fun hji ↦ absurd hji (lt_irrefl _))
        (fun j' _ ↦ borderUpperRight_last_castSucc U u 1 j') j
    · refine Fin.lastCases (fun hji ↦ absurd hji (not_lt.mpr (Fin.le_last i'.castSucc)))
        (fun j' hji ↦ ?_) j
      rw [borderUpperRight_castSucc_castSucc]
      exact hU.isUpperTriangular (Fin.castSucc_lt_castSucc_iff.mp hji)
  · refine Fin.lastCases (borderUpperRight_last_last U u 1) (fun i' ↦ ?_) i
    rw [borderUpperRight_castSucc_castSucc]; exact hU.apply_diag i'
end BorderedMatrix

section ThorntonDefs
/-- Thornton bottom-row pivot scalar $d_m(w, W) = \sum_{s \in \iota} w_s W_{m, s}^2$. -/
@[expose]
def thorntonPivotScalar {R ι : Type*} [Semiring R] [Fintype ι] {m : ℕ}
    (w : ι → R) (W : Matrix (Fin (m + 1)) ι R) : R :=
  ∑ s : ι, w s * W (Fin.last m) s ^ 2

/-- Definitional unfolding of `thorntonPivotScalar w W`. -/
lemma thorntonPivotScalar_def {R ι : Type*} [Semiring R] [Fintype ι] {m : ℕ}
    (w : ι → R) (W : Matrix (Fin (m + 1)) ι R) :
    thorntonPivotScalar w W = ∑ s : ι, w s * W (Fin.last m) s ^ 2 := rfl

section ThorntonFieldDefs
variable {K ι : Type*} [Field K] [Fintype ι]
section StepDefs
variable {m : ℕ} (w : ι → K) (W : Matrix (Fin (m + 1)) ι K)
/-- Thornton off-diagonal pivot column
$u_j(w, W) = d_m(w, W)^{-1} \sum_{s \in \iota} w_s W_{j, s} W_{m, s}$. -/
@[expose]
def thorntonOffDiagCol : Fin m → K :=
  fun j ↦ (thorntonPivotScalar w W)⁻¹ * ∑ s : ι, w s * W j.castSucc s * W (Fin.last m) s

/-- Definitional unfolding of `thorntonOffDiagCol w W`. -/
lemma thorntonOffDiagCol_def : thorntonOffDiagCol w W = fun j ↦
    (thorntonPivotScalar w W)⁻¹ * ∑ s : ι, w s * W j.castSucc s * W (Fin.last m) s := rfl

@[simp, grind =] lemma thorntonOffDiagCol_apply (j : Fin m) : thorntonOffDiagCol w W j =
    (thorntonPivotScalar w W)⁻¹ * ∑ s : ι, w s * W j.castSucc s * W (Fin.last m) s := rfl

/-- Thornton deflated generator matrix $W'(w, W)_{j, s} = W_{j, s} - u_j(w, W) W_{m, s}$. -/
@[expose]
def thorntonDeflate : Matrix (Fin m) ι K :=
  fun j s ↦ W j.castSucc s - thorntonOffDiagCol w W j * W (Fin.last m) s

/-- Definitional unfolding of `thorntonDeflate w W`. -/
lemma thorntonDeflate_def : thorntonDeflate w W =
    fun j s ↦ W j.castSucc s - thorntonOffDiagCol w W j * W (Fin.last m) s := rfl

@[simp, grind =] lemma thorntonDeflate_apply (j : Fin m) (s : ι) :
    thorntonDeflate w W j s = W j.castSucc s - thorntonOffDiagCol w W j * W (Fin.last m) s := rfl
end StepDefs
/-- Thornton's backward modified weighted Gram–Schmidt (MWGS) recursion producing a unipotent
upper-triangular factor $U$ and diagonal variance vector $d$ from a weighted generator $(w, W)$. -/
@[expose]
def thorntonMWGS : {m : ℕ} → (ι → K) → Matrix (Fin m) ι K → Matrix (Fin m) (Fin m) K × (Fin m → K)
  | 0, _, _ => (1, Fin.elim0)
  | _ + 1, w, W =>
    let prev := thorntonMWGS w (thorntonDeflate w W)
    (borderUpperRight prev.1 (thorntonOffDiagCol w W) 1, Fin.snoc prev.2 (thorntonPivotScalar w W))

@[simp, grind =] lemma thorntonMWGS_zero (w : ι → K) (W : Matrix (Fin 0) ι K) :
    thorntonMWGS w W = (1, Fin.elim0) := rfl

@[simp, grind =] lemma thorntonMWGS_succ {m : ℕ} (w : ι → K) (W : Matrix (Fin (m + 1)) ι K) :
    thorntonMWGS w W =
      (borderUpperRight (thorntonMWGS w (thorntonDeflate w W)).1 (thorntonOffDiagCol w W) 1,
        Fin.snoc (thorntonMWGS w (thorntonDeflate w W)).2 (thorntonPivotScalar w W)) := rfl
end ThorntonFieldDefs

section TimeUpdatePreArray
variable {R : Type*} {n q : ℕ}
section Gen
variable [Semiring R] (F U : Matrix (Fin n) (Fin n) R) (G : Matrix (Fin n) (Fin q) R)
/-- Stacked time-update generator matrix $\mathcal{W}_{\mathrm{tu}}(F, U, G) = (F U \; G)$
concatenating the $n$ columns of $F U$ with the $q$ columns of $G$. -/
@[expose]
def thorntonTimeUpdateGen : Matrix (Fin n) (Fin (n + q)) R := fun i ↦ Fin.append ((F * U) i) (G i)

/-- Definitional unfolding of `thorntonTimeUpdateGen F U G`. -/
lemma thorntonTimeUpdateGen_def :
    thorntonTimeUpdateGen F U G = fun i ↦ Fin.append ((F * U) i) (G i) := rfl

@[simp, grind =] lemma thorntonTimeUpdateGen_castAdd (i j : Fin n) :
    thorntonTimeUpdateGen F U G i (Fin.castAdd q j) = (F * U) i j := by
  simp [thorntonTimeUpdateGen_def, Fin.append_left]

@[simp, grind =] lemma thorntonTimeUpdateGen_natAdd (i : Fin n) (k : Fin q) :
    thorntonTimeUpdateGen F U G i (Fin.natAdd n k) = G i k := by
  simp [thorntonTimeUpdateGen_def, Fin.append_right]
end Gen
section Weights
variable (d : Fin n → R) (θ : Fin q → R)
/-- Stacked time-update weight vector $\omega_{\mathrm{tu}}(d, \theta) = (d, \theta)$. -/
@[expose]
def thorntonTimeUpdateWeights : Fin (n + q) → R := Fin.append d θ

/-- Definitional unfolding of `thorntonTimeUpdateWeights d θ`. -/
lemma thorntonTimeUpdateWeights_def : thorntonTimeUpdateWeights d θ = Fin.append d θ := rfl

@[simp, grind =] lemma thorntonTimeUpdateWeights_castAdd (j : Fin n) :
    thorntonTimeUpdateWeights d θ (Fin.castAdd q j) = d j := by
  simp [thorntonTimeUpdateWeights_def, Fin.append_left]

@[simp, grind =] lemma thorntonTimeUpdateWeights_natAdd (k : Fin q) :
    thorntonTimeUpdateWeights d θ (Fin.natAdd n k) = θ k := by
  simp [thorntonTimeUpdateWeights_def, Fin.append_right]
end Weights
end TimeUpdatePreArray
end ThorntonDefs

/-! ### Uniqueness, PosDef Characterization, and Exactness of Thornton MWGS -/

section ThorntonTheorems
private lemma mul_diagonal_mul_transpose_apply {R ι κ : Type*} [CommSemiring R] [Fintype κ]
    [DecidableEq κ] (U : Matrix ι κ R) (d : κ → R) (i j : ι) :
    (U * diagonal d * Uᵀ) i j = ∑ k : κ, d k * U i k * U j k := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma dotProduct_mulVec_mul_diagonal_mul_transpose {R ι κ : Type*} [CommSemiring R]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (W : Matrix ι κ R) (w : κ → R) (x : ι → R) :
    x ⬝ᵥ ((W * diagonal w * Wᵀ) *ᵥ x) = ∑ s : κ, w s * (Wᵀ *ᵥ x) s ^ 2 := by
  calc
    x ⬝ᵥ ((W * diagonal w * Wᵀ) *ᵥ x)
        = x ⬝ᵥ (W *ᵥ (diagonal w *ᵥ (Wᵀ *ᵥ x))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (Wᵀ *ᵥ x) ⬝ᵥ (diagonal w *ᵥ (Wᵀ *ᵥ x)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ∑ s : κ, w s * (Wᵀ *ᵥ x) s ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Global uniqueness of unipotent $U \mathrm{diag}(d) U^\top$ factorizations over any commutative
integral domain when the diagonal factor of the first representation has no zero entries. -/
theorem eq_of_isUpperUnitriangular_mul_diagonal_mul_transpose_eq
    {R n : Type*} [CommRing R] [IsDomain R] [Fintype n] [LinearOrder n]
    {U₁ U₂ : Matrix n n R} {d₁ d₂ : n → R}
    (hU₁ : U₁.IsUpperUnitriangular) (hU₂ : U₂.IsUpperUnitriangular)
    (hd₁ : ∀ i, d₁ i ≠ 0) (hEq : U₁ * diagonal d₁ * U₁ᵀ = U₂ * diagonal d₂ * U₂ᵀ) :
    d₁ = d₂ ∧ U₁ = U₂ := by
  have hcol : ∀ j : n, d₁ j = d₂ j ∧ ∀ i : n, U₁ i j = U₂ i j := by
    intro j
    induction hj : OrderDual.toDual j using WellFoundedLT.induction generalizing j with
    | ind a ih =>
      subst hj
      have hgt : ∀ k : n, j < k → d₁ k = d₂ k ∧ ∀ i : n, U₁ i k = U₂ i k :=
        fun k hjk ↦ ih (OrderDual.toDual k) hjk k rfl
      have hmul_eq : ∀ i : n, d₁ j * U₁ i j = d₂ j * U₂ i j := by
        intro i
        have hij := congr_fun (congr_fun hEq i) j
        rw [mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply] at hij
        have hsplit (U : Matrix n n R) (d : n → R) (hU : U.IsUpperUnitriangular) :
            ∑ k : n, d k * U i k * U j k = d j * U i j +
              ∑ k ∈ Finset.univ.filter (fun k : n ↦ j < k), d k * U i k * U j k := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : n ↦ j < k), add_comm]
          congr 1; rw [Finset.sum_eq_single j]
          · rw [hU.apply_diag j, mul_one]
          · intro k hk hkj
            rw [hU.isUpperTriangular (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) hkj),
              mul_zero]
          · exact fun hmem ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩) hmem
        rw [hsplit U₁ d₁ hU₁, hsplit U₂ d₂ hU₂] at hij
        have htail :
            ∑ k ∈ Finset.univ.filter (fun k : n ↦ j < k), d₁ k * U₁ i k * U₁ j k =
              ∑ k ∈ Finset.univ.filter (fun k : n ↦ j < k), d₂ k * U₂ i k * U₂ j k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨hdk, hUk⟩ := hgt k (Finset.mem_filter.mp hk).2; rw [hdk, hUk i, hUk j]
        rw [htail] at hij; exact add_right_cancel hij
      have hdj : d₁ j = d₂ j := by
        have hjj := hmul_eq j; rwa [hU₁.apply_diag j, hU₂.apply_diag j, mul_one, mul_one] at hjj
      refine ⟨hdj, fun i ↦ ?_⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hprod := hmul_eq i; rw [hdj] at hprod; exact mul_left_cancel₀ (hdj ▸ hd₁ j) hprod
      · rw [hU₁.apply_diag i, hU₂.apply_diag i]
      · rw [hU₁.isUpperTriangular hji, hU₂.isUpperTriangular hji]
  exact ⟨funext fun j ↦ (hcol j).1, Matrix.ext fun i j ↦ (hcol j).2 i⟩

/-- For any upper-unitriangular matrix $U$ over a star-ordered commutative integral domain with
trivial involution, $U \mathrm{diag}(d) U^\top$ is positive definite if and only if every diagonal
entry $d_i$ is strictly positive. -/
theorem posDef_mul_diagonal_mul_transpose_iff
    {R n : Type*} [CommRing R] [IsDomain R] [PartialOrder R] [StarRing R]
    [TrivialStar R] [StarOrderedRing R] [Fintype n] [LinearOrder n]
    {U : Matrix n n R} (hU : U.IsUpperUnitriangular) (d : n → R) :
    (U * diagonal d * Uᵀ).PosDef ↔ ∀ i, 0 < d i := by
  have hUnit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hU.isUnit_det
  have hstar : star U = Uᵀ := by ext i j; simp
  rw [← hstar, hUnit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]

section ThorntonFieldTheorems
variable {K ι : Type*} [Field K] [Fintype ι]
/-- Thornton's MWGS recursion always produces an upper-unitriangular matrix $U$. -/
theorem isUpperUnitriangular_thorntonMWGS {m : ℕ} (w : ι → K) (W : Matrix (Fin m) ι K) :
    (thorntonMWGS w W).1.IsUpperUnitriangular := by
  induction m with
  | zero => rw [thorntonMWGS_zero]; exact Matrix.isUpperUnitriangular_one
  | succ m ih =>
    rw [thorntonMWGS_succ]
    exact isUpperUnitriangular_borderUpperRight (ih (thorntonDeflate w W)) (thorntonOffDiagCol w W)

/-- Weighted orthogonality of every deflated row of `thorntonDeflate w W` against the bottom row of
$W$ whenever the bottom-row pivot scalar is nonzero. -/
theorem thorntonDeflate_weighted_orthog {m : ℕ} (w : ι → K) (W : Matrix (Fin (m + 1)) ι K)
    (hd : thorntonPivotScalar w W ≠ 0) (j : Fin m) :
    ∑ s : ι, w s * thorntonDeflate w W j s * W (Fin.last m) s = 0 := by
  simp only [thorntonDeflate_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hsum : ∑ s : ι, w s * (thorntonOffDiagCol w W j * W (Fin.last m) s) * W (Fin.last m) s =
      thorntonOffDiagCol w W j * thorntonPivotScalar w W := by
    rw [thorntonPivotScalar_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum, thorntonOffDiagCol_apply, mul_comm (thorntonPivotScalar w W)⁻¹, mul_assoc,
    inv_mul_cancel₀ hd, mul_one, sub_self]

/-- Exact weighted Gram reconstruction for Thornton's MWGS factorization over any field whenever all
computed diagonal factors are nonzero. -/
theorem thorntonMWGS_mul_diagonal_mul_transpose [DecidableEq ι] {m : ℕ}
    (w : ι → K) (W : Matrix (Fin m) ι K) (hd : ∀ i : Fin m, (thorntonMWGS w W).2 i ≠ 0) :
    (thorntonMWGS w W).1 * diagonal (thorntonMWGS w W).2 * (thorntonMWGS w W).1ᵀ =
      W * diagonal w * Wᵀ := by
  induction m with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    set W' := thorntonDeflate w W; set u := thorntonOffDiagCol w W
    set dlast := thorntonPivotScalar w W
    set U' := (thorntonMWGS w W').1; set d' := (thorntonMWGS w W').2
    have hd_last : dlast ≠ 0 := by simpa [dlast, thorntonMWGS_succ] using hd (Fin.last m)
    have hprev : U' * diagonal d' * U'ᵀ = W' * diagonal w * W'ᵀ :=
      ih W' fun j ↦ by simpa [d', W', thorntonMWGS_succ] using hd j.castSucc
    ext i l; rw [thorntonMWGS_succ]
    simp only [mul_diagonal_mul_transpose_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · simp only [borderUpperRight_last_castSucc, borderUpperRight_last_last, mul_zero,
          Finset.sum_const_zero, zero_add, mul_one, thorntonPivotScalar_def, sq, mul_assoc]
      · simp only [borderUpperRight_last_castSucc, borderUpperRight_last_last,
          borderUpperRight_castSucc_last, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
          mul_one]
        rw [thorntonOffDiagCol_apply, mul_inv_cancel_left₀ hd_last]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · simp only [borderUpperRight_last_castSucc, borderUpperRight_last_last,
          borderUpperRight_castSucc_last, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
        rw [thorntonOffDiagCol_apply, mul_inv_cancel_left₀ hd_last]
      · simp only [borderUpperRight_castSucc_castSucc, borderUpperRight_castSucc_last]
        have hprev_il := congr_fun (congr_fun hprev i') l'
        rw [mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply] at hprev_il
        change (∑ k : Fin m, d' k * U' i' k * U' l' k) + dlast * u i' * u l' =
          ∑ s : ι, w s * W i'.castSucc s * W l'.castSucc s
        rw [hprev_il]
        have hdecomp : ∑ s : ι, w s * W i'.castSucc s * W l'.castSucc s =
            (∑ s : ι, w s * W' i' s * W' l' s) +
              u l' * (∑ s : ι, w s * W' i' s * W (Fin.last m) s) +
              u i' * (∑ s : ι, w s * W' l' s * W (Fin.last m) s) + dlast * u i' * u l' := by
          dsimp only [dlast]; rw [thorntonPivotScalar_def]
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hiW : W i'.castSucc s = W' i' s + u i' * W (Fin.last m) s := by
            simp [W', u, thorntonDeflate_apply]
          have hlW : W l'.castSucc s = W' l' s + u l' * W (Fin.last m) s := by
            simp [W', u, thorntonDeflate_apply]
          rw [hiW, hlW]; ring
        rw [hdecomp, thorntonDeflate_weighted_orthog w W hd_last i',
          thorntonDeflate_weighted_orthog w W hd_last l', mul_zero, mul_zero, add_zero, add_zero]

/-- Uniqueness of Thornton's MWGS factorization among all upper-unitriangular $U D U^\top$
factorizations of $W \mathrm{diag}(w) W^\top$. -/
theorem eq_thorntonMWGS_of_mul_diagonal_mul_transpose_eq [DecidableEq ι] {m : ℕ}
    {w : ι → K} {W : Matrix (Fin m) ι K} (hd : ∀ i : Fin m, (thorntonMWGS w W).2 i ≠ 0)
    {U : Matrix (Fin m) (Fin m) K} {d : Fin m → K}
    (hU : U.IsUpperUnitriangular) (hEq : U * diagonal d * Uᵀ = W * diagonal w * Wᵀ) :
    U = (thorntonMWGS w W).1 ∧ d = (thorntonMWGS w W).2 := by
  have huniq := eq_of_isUpperUnitriangular_mul_diagonal_mul_transpose_eq
    (isUpperUnitriangular_thorntonMWGS w W) hU hd
    ((thorntonMWGS_mul_diagonal_mul_transpose w W hd).trans hEq.symm)
  exact ⟨huniq.2.symm, huniq.1.symm⟩

section OrderedField
variable [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq ι]
/-- Over any linearly ordered field, if the weighted Gram matrix $W \mathrm{diag}(w) W^\top$ defines
a strictly positive quadratic form, then every diagonal factor produced by Thornton's MWGS recursion
is strictly positive. -/
theorem thorntonMWGS_pos_of_dotProduct_mulVec_pos {m : ℕ} (w : ι → K) (W : Matrix (Fin m) ι K)
    (hM : ∀ x : Fin m → K, x ≠ 0 → 0 < x ⬝ᵥ ((W * diagonal w * Wᵀ) *ᵥ x)) :
    ∀ i : Fin m, 0 < (thorntonMWGS w W).2 i := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    have hlast : 0 < thorntonPivotScalar w W := by
      have he_ne : (Pi.single (Fin.last m) (1 : K) : Fin (m + 1) → K) ≠ 0 := fun h0 ↦ by
        simpa using congr_fun h0 (Fin.last m)
      have hpos := hM (Pi.single (Fin.last m) (1 : K)) he_ne
      have heval : Pi.single (Fin.last m) (1 : K) ⬝ᵥ
            ((W * diagonal w * Wᵀ) *ᵥ Pi.single (Fin.last m) (1 : K)) =
          thorntonPivotScalar w W := by
        rw [dotProduct_mulVec_mul_diagonal_mul_transpose, thorntonPivotScalar_def]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hmul : (Wᵀ *ᵥ Pi.single (Fin.last m) (1 : K)) s = W (Fin.last m) s := by
          simp [Matrix.mulVec_single]
        rw [hmul]
      rwa [heval] at hpos
    have hdef_pos : ∀ y : Fin m → K, y ≠ 0 →
        0 < y ⬝ᵥ ((thorntonDeflate w W * diagonal w * (thorntonDeflate w W)ᵀ) *ᵥ y) := by
      intro y hy
      set x : Fin (m + 1) → K := Fin.snoc y (-(y ⬝ᵥ thorntonOffDiagCol w W))
      have hx_ne : x ≠ 0 :=
        fun hx0 ↦ hy (funext fun j ↦ by simpa [x] using congr_fun hx0 j.castSucc)
      have hmul_eq : Wᵀ *ᵥ x = (thorntonDeflate w W)ᵀ *ᵥ y := by
        ext s
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_castSucc, x,
          Fin.snoc_castSucc, Fin.snoc_last, thorntonDeflate_apply, sub_mul, Finset.sum_sub_distrib,
          mul_neg, Finset.mul_sum]
        rw [sub_eq_add_neg]; congr 1; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hquad := hM x hx_ne
      rwa [dotProduct_mulVec_mul_diagonal_mul_transpose, hmul_eq,
        ← dotProduct_mulVec_mul_diagonal_mul_transpose] at hquad
    have hprev := ih (thorntonDeflate w W) hdef_pos
    intro i; rw [thorntonMWGS_succ]
    refine Fin.lastCases (by simpa using hlast) (fun j ↦ by simpa using hprev j) i

/-- Over any linearly ordered field, strict positivity of the quadratic form of
$W \mathrm{diag}(w) W^\top$ implies both strict positivity of all Thornton MWGS diagonal factors and
exact weighted Gram reconstruction. -/
theorem thorntonMWGS_pos_and_eq_of_dotProduct_mulVec_pos {m : ℕ} (w : ι → K)
    (W : Matrix (Fin m) ι K)
    (hM : ∀ x : Fin m → K, x ≠ 0 → 0 < x ⬝ᵥ ((W * diagonal w * Wᵀ) *ᵥ x)) :
    (∀ i : Fin m, 0 < (thorntonMWGS w W).2 i) ∧
      (thorntonMWGS w W).1 * diagonal (thorntonMWGS w W).2 * (thorntonMWGS w W).1ᵀ =
        W * diagonal w * Wᵀ := by
  have hpos := thorntonMWGS_pos_of_dotProduct_mulVec_pos w W hM
  exact ⟨hpos, thorntonMWGS_mul_diagonal_mul_transpose w W fun i ↦ (hpos i).ne'⟩

/-- Over any linearly ordered field, if all weights $w_s$ are strictly positive and $W^\top$ has
injective action on vectors, then Thornton's MWGS recursion yields strictly positive diagonal
factors and an exact factorization of $W \mathrm{diag}(w) W^\top$. -/
theorem thorntonMWGS_pos_and_eq_of_weights_pos {m : ℕ} {w : ι → K} {W : Matrix (Fin m) ι K}
    (hw : ∀ s : ι, 0 < w s) (hW : Function.Injective Wᵀ.mulVec) :
    (∀ i : Fin m, 0 < (thorntonMWGS w W).2 i) ∧
      (thorntonMWGS w W).1 * diagonal (thorntonMWGS w W).2 * (thorntonMWGS w W).1ᵀ =
        W * diagonal w * Wᵀ := by
  refine thorntonMWGS_pos_and_eq_of_dotProduct_mulVec_pos w W fun x hx ↦ ?_
  rw [dotProduct_mulVec_mul_diagonal_mul_transpose]
  have hWx : Wᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hW (h0.trans (Matrix.mulVec_zero Wᵀ).symm))
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ι, (Wᵀ *ᵥ x) s₀ ≠ 0 := Function.ne_iff.mp hWx
  exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (hw s).le (sq_nonneg _))
    ⟨s₀, Finset.mem_univ s₀, mul_pos (hw s₀) (sq_pos_of_ne_zero hs₀)⟩

/-- Over any linearly ordered field with trivial involution (in particular `ℝ`), positive
definiteness of $W \mathrm{diag}(w) W^\top$ implies strict positivity of all Thornton MWGS diagonal
factors and exact weighted Gram reconstruction. -/
theorem thorntonMWGS_pos_and_eq_of_posDef [StarRing K] [TrivialStar K] {m : ℕ}
    {w : ι → K} {W : Matrix (Fin m) ι K} (hM : (W * diagonal w * Wᵀ).PosDef) :
    (∀ i : Fin m, 0 < (thorntonMWGS w W).2 i) ∧
      (thorntonMWGS w W).1 * diagonal (thorntonMWGS w W).2 * (thorntonMWGS w W).1ᵀ =
        W * diagonal w * Wᵀ :=
  thorntonMWGS_pos_and_eq_of_dotProduct_mulVec_pos w W fun x hx ↦ by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hx
end OrderedField
end ThorntonFieldTheorems
end ThorntonTheorems

/-! ### Bierman Forward Carry Recursion and Scalar UD Measurement Update -/

section BiermanDefs
section BiermanCarryDefs
variable {R : Type*} [Semiring R] {n : ℕ} (f v : Fin n → R) (r : R) (U : Matrix (Fin n) (Fin n) R)
/-- Bierman's forward carry sequence $(\alpha_t, b_t)_{t \in \mathbb{N}}$ accumulating the scalar
innovation denominator $\alpha_t$ and unnormalized Kalman gain vector $b_t$. -/
@[expose]
def biermanCarry : ℕ → R × (Fin n → R)
  | 0 => (r, 0)
  | t + 1 =>
    let prev := biermanCarry t
    if h : t < n then
      (prev.1 + f ⟨t, h⟩ * v ⟨t, h⟩, fun i ↦ prev.2 i + U i ⟨t, h⟩ * v ⟨t, h⟩)
    else prev

@[simp, grind =] lemma biermanCarry_zero : biermanCarry f v r U 0 = (r, 0) := rfl

/-- Definitional one-step unfolding of `biermanCarry f v r U (t + 1)`. -/
lemma biermanCarry_succ (t : ℕ) : biermanCarry f v r U (t + 1) =
    let prev := biermanCarry f v r U t
    if h : t < n then
      (prev.1 + f ⟨t, h⟩ * v ⟨t, h⟩, fun i ↦ prev.2 i + U i ⟨t, h⟩ * v ⟨t, h⟩)
    else prev := rfl

@[simp, grind =] lemma biermanCarry_succ_of_lt {t : ℕ} (ht : t < n) :
    biermanCarry f v r U (t + 1) =
      ((biermanCarry f v r U t).1 + f ⟨t, ht⟩ * v ⟨t, ht⟩,
        fun i ↦ (biermanCarry f v r U t).2 i + U i ⟨t, ht⟩ * v ⟨t, ht⟩) := by
  simp [biermanCarry_succ, ht]

@[simp, grind =] lemma biermanCarry_succ_of_ge {t : ℕ} (ht : n ≤ t) :
    biermanCarry f v r U (t + 1) = biermanCarry f v r U t := by
  simp [biermanCarry_succ, not_lt.mpr ht]
end BiermanCarryDefs

section BiermanUpdateDefs
variable {K : Type*} [Field K] {n : ℕ} (h : Fin n → K) (r : K) (U : Matrix (Fin n) (Fin n) K)
  (d : Fin n → K)
/-- Bierman's square-root-free scalar UD measurement update returning the updated unipotent factor,
updated diagonal variance vector, and scalar Kalman gain vector $(U^+, d^+, k^+)$. -/
@[expose]
def biermanScalarUpdate : Matrix (Fin n) (Fin n) K × (Fin n → K) × (Fin n → K) :=
  let f : Fin n → K := Uᵀ *ᵥ h
  let v : Fin n → K := fun j ↦ d j * f j
  let carry := biermanCarry f v r U
  (fun i j ↦ U i j - (f j / (carry j.1).1) * (carry j.1).2 i,
   fun j ↦ d j * (carry j.1).1 / (carry (j.1 + 1)).1,
   fun i ↦ (carry n).2 i / (carry n).1)

/-- Definitional unfolding of `biermanScalarUpdate h r U d`. -/
lemma biermanScalarUpdate_def : biermanScalarUpdate h r U d =
    let f : Fin n → K := Uᵀ *ᵥ h
    let v : Fin n → K := fun j ↦ d j * f j
    let carry := biermanCarry f v r U
    (fun i j ↦ U i j - (f j / (carry j.1).1) * (carry j.1).2 i,
     fun j ↦ d j * (carry j.1).1 / (carry (j.1 + 1)).1,
     fun i ↦ (carry n).2 i / (carry n).1) := rfl

@[simp, grind =] lemma biermanScalarUpdate_fst_apply (i j : Fin n) :
    (biermanScalarUpdate h r U d).1 i j = U i j -
      ((Uᵀ *ᵥ h) j / (biermanCarry (Uᵀ *ᵥ h) (fun k ↦ d k * (Uᵀ *ᵥ h) k) r U j.1).1) *
        (biermanCarry (Uᵀ *ᵥ h) (fun k ↦ d k * (Uᵀ *ᵥ h) k) r U j.1).2 i := rfl

@[simp, grind =] lemma biermanScalarUpdate_snd_fst_apply (j : Fin n) :
    (biermanScalarUpdate h r U d).2.1 j =
      d j * (biermanCarry (Uᵀ *ᵥ h) (fun k ↦ d k * (Uᵀ *ᵥ h) k) r U j.1).1 /
        (biermanCarry (Uᵀ *ᵥ h) (fun k ↦ d k * (Uᵀ *ᵥ h) k) r U (j.1 + 1)).1 := rfl

@[simp, grind =] lemma biermanScalarUpdate_snd_snd_apply (i : Fin n) :
    (biermanScalarUpdate h r U d).2.2 i =
      (biermanCarry (Uᵀ *ᵥ h) (fun k ↦ d k * (Uᵀ *ᵥ h) k) r U n).2 i /
        (biermanCarry (Uᵀ *ᵥ h) (fun k ↦ d k * (Uᵀ *ᵥ h) k) r U n).1 := rfl
end BiermanUpdateDefs
end BiermanDefs

/-! ### Bierman Exactness, Positivity, and Kalman Filter Bridges -/

section BiermanTheorems
/-- Closed partial-sum formula for the scalar carry $\alpha_t$ at step $0 \le t \le n$. -/
theorem biermanCarry_fst_eq_sum {R : Type*} [Semiring R] {n : ℕ}
    (f v : Fin n → R) (r : R) (U : Matrix (Fin n) (Fin n) R) {t : ℕ} (ht : t ≤ n) :
    (biermanCarry f v r U t).1 =
      r + ∑ s : Fin t, f (Fin.castLE ht s) * v (Fin.castLE ht s) := by
  induction t with
  | zero => simp [biermanCarry_zero]
  | succ t ih =>
    have hlt : t < n := Nat.lt_of_succ_le ht
    rw [biermanCarry_succ_of_lt _ _ _ _ hlt]; dsimp only
    rw [ih hlt.le, Fin.sum_univ_castSucc, add_assoc]; rfl

/-- Closed partial-sum formula for the vector carry $b_{t, i}$ at step $0 \le t \le n$. -/
theorem biermanCarry_snd_eq_sum {R : Type*} [Semiring R] {n : ℕ}
    (f v : Fin n → R) (r : R) (U : Matrix (Fin n) (Fin n) R) {t : ℕ} (ht : t ≤ n) (i : Fin n) :
    (biermanCarry f v r U t).2 i =
      ∑ s : Fin t, U i (Fin.castLE ht s) * v (Fin.castLE ht s) := by
  induction t with
  | zero => simp [biermanCarry_zero]
  | succ t ih =>
    have hlt : t < n := Nat.lt_of_succ_le ht
    rw [biermanCarry_succ_of_lt _ _ _ _ hlt]; dsimp only
    rw [ih hlt.le, Fin.sum_univ_castSucc]; rfl

/-- At the terminal step $t = n$, the Bierman scalar carry equals the scalar innovation variance
$r + h^\top (U \mathrm{diag}(d) U^\top) h$. -/
theorem biermanCarry_fst_eq_quad {R : Type*} [CommSemiring R] {n : ℕ}
    (h : Fin n → R) (r : R) (U : Matrix (Fin n) (Fin n) R) (d : Fin n → R) :
    (biermanCarry (Uᵀ *ᵥ h) (fun j ↦ d j * (Uᵀ *ᵥ h) j) r U n).1 =
      r + h ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ h) := by
  rw [biermanCarry_fst_eq_sum _ _ _ _ le_rfl, dotProduct_mulVec_mul_diagonal_mul_transpose]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  change (Uᵀ *ᵥ h) s * (d s * (Uᵀ *ᵥ h) s) = d s * (Uᵀ *ᵥ h) s ^ 2; ring

/-- At the terminal step $t = n$, the Bierman vector carry equals the cross-covariance vector
$(U \mathrm{diag}(d) U^\top) h$. -/
theorem biermanCarry_snd_eq_mulVec {R : Type*} [CommSemiring R] {n : ℕ}
    (h : Fin n → R) (r : R) (U : Matrix (Fin n) (Fin n) R) (d : Fin n → R) :
    (biermanCarry (Uᵀ *ᵥ h) (fun j ↦ d j * (Uᵀ *ᵥ h) j) r U n).2 =
      (U * diagonal d * Uᵀ) *ᵥ h := by
  ext i; rw [biermanCarry_snd_eq_sum _ _ _ _ le_rfl]
  simp only [Matrix.mulVec, dotProduct, mul_diagonal_mul_transpose_apply, Finset.sum_mul,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change U i s * (d s * (U k s * h k)) = d s * U i s * U k s * h k; ring

section BiermanFieldTheorems
variable {K : Type*} [Field K] {n : ℕ}
/-- Bierman's scalar UD measurement update preserves upper unitriangularity of $U$ unconditionally
over any field. -/
theorem isUpperUnitriangular_biermanScalarUpdate (h : Fin n → K) (r : K)
    {U : Matrix (Fin n) (Fin n) K} (d : Fin n → K) (hU : U.IsUpperUnitriangular) :
    (biermanScalarUpdate h r U d).1.IsUpperUnitriangular := by
  have hb_zero : ∀ i j : Fin n, j ≤ i →
      (biermanCarry (Uᵀ *ᵥ h) (fun k ↦ d k * (Uᵀ *ᵥ h) k) r U j.1).2 i = 0 := by
    intro i j hji; rw [biermanCarry_snd_eq_sum _ _ _ _ j.2.le]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hU0 : U i (Fin.castLE j.2.le s) = 0 :=
      hU.isUpperTriangular (lt_of_lt_of_le (Fin.lt_def.mpr s.2) hji)
    rw [hU0, zero_mul]
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [biermanScalarUpdate_fst_apply, hb_zero i j hji.le, mul_zero, sub_zero,
      hU.isUpperTriangular hji]
  · rw [biermanScalarUpdate_fst_apply, hb_zero i i le_rfl, mul_zero, sub_zero, hU.apply_diag i]

/-- Bierman's scalar gain vector equals $(r + h^\top P h)^{-1} P h$ for
$P = U \mathrm{diag}(d) U^\top$ over any field (with the convention $x / 0 = 0 = 0^{-1} x$). -/
theorem biermanScalarUpdate_gain_eq (h : Fin n → K) (r : K) (U : Matrix (Fin n) (Fin n) K)
    (d : Fin n → K) :
    (biermanScalarUpdate h r U d).2.2 =
      (r + h ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ h))⁻¹ • ((U * diagonal d * Uᵀ) *ᵥ h) := by
  ext i
  rw [biermanScalarUpdate_snd_snd_apply, biermanCarry_fst_eq_quad, biermanCarry_snd_eq_mulVec,
    Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Field-level exact rank-one covariance update identity for Bierman's scalar UD update whenever
every intermediate carry scalar $\alpha_t$ ($0 \le t \le n$) is nonzero. -/
theorem biermanScalarUpdate_mul_diagonal_mul_transpose (h : Fin n → K) (r : K)
    (U : Matrix (Fin n) (Fin n) K) (d : Fin n → K)
    (hα : ∀ t ≤ n, (biermanCarry (Uᵀ *ᵥ h) (fun j ↦ d j * (Uᵀ *ᵥ h) j) r U t).1 ≠ 0) :
    (biermanScalarUpdate h r U d).1 * diagonal (biermanScalarUpdate h r U d).2.1 *
        (biermanScalarUpdate h r U d).1ᵀ =
      U * diagonal d * Uᵀ -
        (r + h ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ h))⁻¹ •
          vecMulVec ((U * diagonal d * Uᵀ) *ᵥ h) ((U * diagonal d * Uᵀ) *ᵥ h) := by
  set f : Fin n → K := Uᵀ *ᵥ h; set v : Fin n → K := fun j ↦ d j * f j
  set carry := biermanCarry f v r U
  ext i l
  simp only [mul_diagonal_mul_transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, biermanScalarUpdate_fst_apply,
    biermanScalarUpdate_snd_fst_apply]
  have hstep : ∀ j : Fin n,
      (d j * (carry j.1).1 / (carry (j.1 + 1)).1) *
          (U i j - (f j / (carry j.1).1) * (carry j.1).2 i) *
          (U l j - (f j / (carry j.1).1) * (carry j.1).2 l) +
        ((carry (j.1 + 1)).2 i * (carry (j.1 + 1)).2 l / (carry (j.1 + 1)).1 -
          (carry j.1).2 i * (carry j.1).2 l / (carry j.1).1) = d j * U i j * U l j := by
    intro j
    have hαj : (carry j.1).1 ≠ 0 := hα j.1 j.2.le
    have hαj1 : (carry (j.1 + 1)).1 ≠ 0 := hα (j.1 + 1) j.2
    have hsucc : carry (j.1 + 1) = ((carry j.1).1 + f j * (d j * f j),
        fun a ↦ (carry j.1).2 a + U a j * (d j * f j)) := by simp [carry, f, v]
    have hα_step := congr_arg Prod.fst hsucc
    have hbi_step := congr_fun (congr_arg Prod.snd hsucc) i
    have hbl_step := congr_fun (congr_arg Prod.snd hsucc) l
    rw [hbi_step, hbl_step]; field_simp [hαj, hαj1]; rw [hα_step]; ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun j _ ↦ hstep j
  rw [Finset.sum_add_distrib] at hsum
  have htelesc : ∑ j : Fin n,
        ((carry (j.1 + 1)).2 i * (carry (j.1 + 1)).2 l / (carry (j.1 + 1)).1 -
          (carry j.1).2 i * (carry j.1).2 l / (carry j.1).1) =
      (r + h ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ h))⁻¹ *
        (((U * diagonal d * Uᵀ) *ᵥ h) i * ((U * diagonal d * Uᵀ) *ᵥ h) l) := by
    let g : ℕ → K := fun t ↦ (carry t).2 i * (carry t).2 l / (carry t).1
    change ∑ j : Fin n, (g (j.1 + 1) - g j.1) = _
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ g (t + 1) - g t) n, Finset.sum_range_sub g n]
    have hg0 : g 0 = 0 := by simp [g, carry]
    rw [hg0, sub_zero]
    simp only [g, carry, f, v, biermanCarry_fst_eq_quad, biermanCarry_snd_eq_mulVec, div_eq_inv_mul]
  rw [htelesc] at hsum; exact eq_sub_of_add_eq hsum

section OrderedField
variable [LinearOrder K] [IsStrictOrderedRing K]
/-- Over any linearly ordered field, if $r > 0$ and $d_j \ge 0$ for all $j$, then Bierman's scalar
carry $\alpha_t$ is strictly positive for every $t \in \mathbb{N}$. -/
theorem biermanCarry_fst_pos (h : Fin n → K) {r : K} (U : Matrix (Fin n) (Fin n) K)
    {d : Fin n → K} (hr : 0 < r) (hd : ∀ j, 0 ≤ d j) (t : ℕ) :
    0 < (biermanCarry (Uᵀ *ᵥ h) (fun j ↦ d j * (Uᵀ *ᵥ h) j) r U t).1 := by
  induction t with
  | zero => simpa [biermanCarry_zero] using hr
  | succ t ih =>
    by_cases ht : t < n
    · rw [biermanCarry_succ_of_lt _ _ _ _ ht]
      have hterm : 0 ≤ (Uᵀ *ᵥ h) ⟨t, ht⟩ * (d ⟨t, ht⟩ * (Uᵀ *ᵥ h) ⟨t, ht⟩) := by
        have hsq : (Uᵀ *ᵥ h) ⟨t, ht⟩ * (d ⟨t, ht⟩ * (Uᵀ *ᵥ h) ⟨t, ht⟩) =
            d ⟨t, ht⟩ * (Uᵀ *ᵥ h) ⟨t, ht⟩ ^ 2 := by ring
        rw [hsq]; exact mul_nonneg (hd ⟨t, ht⟩) (sq_nonneg _)
      exact add_pos_of_pos_of_nonneg ih hterm
    · rw [biermanCarry_succ_of_ge _ _ _ _ (not_lt.mp ht)]; exact ih

/-- Over any linearly ordered field, Bierman's rank-one covariance identity holds unconditionally
whenever $r > 0$ and $d_j \ge 0$ for all $j$. -/
theorem biermanScalarUpdate_mul_diagonal_mul_transpose_of_pos (h : Fin n → K) {r : K}
    (U : Matrix (Fin n) (Fin n) K) {d : Fin n → K} (hr : 0 < r) (hd : ∀ j, 0 ≤ d j) :
    (biermanScalarUpdate h r U d).1 * diagonal (biermanScalarUpdate h r U d).2.1 *
        (biermanScalarUpdate h r U d).1ᵀ =
      U * diagonal d * Uᵀ -
        (r + h ⬝ᵥ ((U * diagonal d * Uᵀ) *ᵥ h))⁻¹ •
          vecMulVec ((U * diagonal d * Uᵀ) *ᵥ h) ((U * diagonal d * Uᵀ) *ᵥ h) :=
  biermanScalarUpdate_mul_diagonal_mul_transpose h r U d fun t _ ↦
    (biermanCarry_fst_pos h U hr hd t).ne'

/-- Over any linearly ordered field, Bierman's scalar UD update preserves strict positivity of the
diagonal variance factors whenever $r > 0$ and $d_j > 0$ for all $j$. -/
theorem biermanScalarUpdate_diag_pos (h : Fin n → K) {r : K} (U : Matrix (Fin n) (Fin n) K)
    {d : Fin n → K} (hr : 0 < r) (hd : ∀ j, 0 < d j) (j : Fin n) :
    0 < (biermanScalarUpdate h r U d).2.1 j := by
  rw [biermanScalarUpdate_snd_fst_apply]
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ (hd k).le
  exact div_pos (mul_pos (hd j) (biermanCarry_fst_pos h U hr hd_nn j.1))
    (biermanCarry_fst_pos h U hr hd_nn (j.1 + 1))
end OrderedField
end BiermanFieldTheorems

/-! ### Bridges to Kalman Time and Scalar Measurement Updates -/

/-- Algebraic expansion of the stacked time-update weighted Gram matrix
$\mathcal{W}_{\mathrm{tu}}(F, U, G)\,\mathrm{diag}(\omega_{\mathrm{tu}}(d, \theta))\,
\mathcal{W}_{\mathrm{tu}}(F, U, G)^\top = F(U \mathrm{diag}(d) U^\top) F^\top +
G \mathrm{diag}(\theta) G^\top$. -/
theorem thorntonTimeUpdateGen_mul_diagonal_mul_transpose {R : Type*} [CommSemiring R] {n q : ℕ}
    (F U : Matrix (Fin n) (Fin n) R) (G : Matrix (Fin n) (Fin q) R)
    (d : Fin n → R) (θ : Fin q → R) :
    thorntonTimeUpdateGen F U G * diagonal (thorntonTimeUpdateWeights d θ) *
        (thorntonTimeUpdateGen F U G)ᵀ =
      F * (U * diagonal d * Uᵀ) * Fᵀ + G * diagonal θ * Gᵀ := by
  have hFU : (F * U) * diagonal d * (F * U)ᵀ = F * (U * diagonal d * Uᵀ) * Fᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [← hFU]; ext i l
  simp only [Matrix.add_apply, mul_diagonal_mul_transpose_apply, Fin.sum_univ_add,
    thorntonTimeUpdateGen_castAdd, thorntonTimeUpdateGen_natAdd,
    thorntonTimeUpdateWeights_castAdd, thorntonTimeUpdateWeights_natAdd]

/-- Real identification of the stacked time-update weighted Gram matrix with
`ProbabilityTheory.kalmanTimeUpdateCov`. -/
theorem thorntonTimeUpdateGen_eq_kalmanTimeUpdateCov {n q : ℕ}
    (F U : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (d : Fin n → ℝ) (θ : Fin q → ℝ) :
    thorntonTimeUpdateGen F U G * diagonal (thorntonTimeUpdateWeights d θ) *
        (thorntonTimeUpdateGen F U G)ᵀ =
      kalmanTimeUpdateCov F G (diagonal θ) (U * diagonal d * Uᵀ) :=
  thorntonTimeUpdateGen_mul_diagonal_mul_transpose F U G d θ

/-- Positive definiteness of `kalmanTimeUpdateCov F G (diagonal θ) (U * diagonal d * Uᵀ)` when $F$
is invertible, $U$ is upper unitriangular, $d > 0$, and $\theta \ge 0$. -/
theorem posDef_kalmanTimeUpdateCov_of_ud {n q : ℕ}
    {F U : Matrix (Fin n) (Fin n) ℝ} (G : Matrix (Fin n) (Fin q) ℝ)
    {d : Fin n → ℝ} {θ : Fin q → ℝ}
    (hF : IsUnit F) (hU : U.IsUpperUnitriangular) (hd : ∀ i, 0 < d i) (hθ : ∀ j, 0 ≤ θ j) :
    (kalmanTimeUpdateCov F G (diagonal θ) (U * diagonal d * Uᵀ)).PosDef := by
  rw [kalmanTimeUpdateCov_def]
  have hFPF : (F * (U * diagonal d * Uᵀ) * Fᵀ).PosDef := by
    have hstar : star F = Fᵀ := by ext i j; simp
    rw [← hstar, hF.posDef_star_right_conjugate_iff]
    exact (posDef_mul_diagonal_mul_transpose_iff hU d).mpr hd
  have hGΘG : (G * diagonal θ * Gᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_diagonal_iff.mpr hθ).mul_mul_conjTranspose_same G
  exact hFPF.add_posSemidef hGΘG

/-- Complete bridge from Thornton's MWGS factorization of the stacked time-update pre-array to
`kalmanTimeUpdateCov` whenever the predicted covariance is positive definite. -/
theorem thorntonMWGS_kalmanTimeUpdateCov {n q : ℕ}
    (F U : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (d : Fin n → ℝ) (θ : Fin q → ℝ)
    (hT : (kalmanTimeUpdateCov F G (diagonal θ) (U * diagonal d * Uᵀ)).PosDef) :
    (thorntonMWGS (thorntonTimeUpdateWeights d θ)
        (thorntonTimeUpdateGen F U G)).1.IsUpperUnitriangular ∧
      (∀ i, 0 < (thorntonMWGS (thorntonTimeUpdateWeights d θ)
        (thorntonTimeUpdateGen F U G)).2 i) ∧
      (thorntonMWGS (thorntonTimeUpdateWeights d θ) (thorntonTimeUpdateGen F U G)).1 *
          diagonal (thorntonMWGS (thorntonTimeUpdateWeights d θ)
            (thorntonTimeUpdateGen F U G)).2 *
          (thorntonMWGS (thorntonTimeUpdateWeights d θ) (thorntonTimeUpdateGen F U G)).1ᵀ =
        kalmanTimeUpdateCov F G (diagonal θ) (U * diagonal d * Uᵀ) := by
  have hM : (thorntonTimeUpdateGen F U G * diagonal (thorntonTimeUpdateWeights d θ) *
      (thorntonTimeUpdateGen F U G)ᵀ).PosDef := by
    rwa [thorntonTimeUpdateGen_eq_kalmanTimeUpdateCov]
  obtain ⟨hpos, hrec⟩ := thorntonMWGS_pos_and_eq_of_posDef hM
  exact ⟨isUpperUnitriangular_thorntonMWGS _ _, hpos,
    hrec.trans (thorntonTimeUpdateGen_eq_kalmanTimeUpdateCov F U G d θ)⟩

/-- On any one-element measurement index type `[Unique nz]`, Bierman's terminal carry scalar
$\alpha_n$ coincides with the unique entry of `kalmanInnovCov`. -/
theorem biermanCarry_fst_eq_kalmanInnovCov {nz : Type*} [Unique nz] {n : ℕ}
    (H : Matrix nz (Fin n) ℝ) (R : Matrix nz nz ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (biermanCarry (Uᵀ *ᵥ H default) (fun j ↦ d j * (Uᵀ *ᵥ H default) j)
        (R default default) U n).1 =
      kalmanInnovCov H R (U * diagonal d * Uᵀ) default default := by
  rw [biermanCarry_fst_eq_quad, kalmanInnovCov_apply, Matrix.add_apply, add_comm]; congr 1
  have hquad (M : Matrix (Fin n) (Fin n) ℝ) :
      H default ⬝ᵥ (M *ᵥ H default) = (H * M * Hᵀ) default default := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  exact hquad (U * diagonal d * Uᵀ)

/-- Complete bridge from Bierman's scalar UD measurement update to `kalmanInnovCov`,
`kalmanFilterGain`, and `kalmanMeasUpdateCov` on any one-element measurement coordinate type
`[Unique nz]`. -/
theorem biermanScalarUpdate_kalmanMeasUpdateCov {nz : Type*} [Unique nz] {n : ℕ}
    (H : Matrix nz (Fin n) ℝ) (R : Matrix nz nz ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hr : 0 < R default default) (hd : ∀ j, 0 ≤ d j) :
    0 < kalmanInnovCov H R (U * diagonal d * Uᵀ) default default ∧
      (fun i (_ : nz) ↦ (biermanScalarUpdate (H default) (R default default) U d).2.2 i) =
        kalmanFilterGain H R (U * diagonal d * Uᵀ) ∧
      (biermanScalarUpdate (H default) (R default default) U d).1 *
          diagonal (biermanScalarUpdate (H default) (R default default) U d).2.1 *
          (biermanScalarUpdate (H default) (R default default) U d).1ᵀ =
        kalmanMeasUpdateCov H R (U * diagonal d * Uᵀ) := by
  set P : Matrix (Fin n) (Fin n) ℝ := U * diagonal d * Uᵀ
  set S : Matrix nz nz ℝ := kalmanInnovCov H R P
  have hS_eq : S default default = R default default + H default ⬝ᵥ (P *ᵥ H default) := by
    rw [← biermanCarry_fst_eq_quad, biermanCarry_fst_eq_kalmanInnovCov]
  have hS_pos : 0 < S default default := by
    rw [hS_eq, ← biermanCarry_fst_eq_quad]; exact biermanCarry_fst_pos (H default) U hr hd n
  have hS_inv : S⁻¹ = Matrix.of (fun _ _ ↦ (S default default)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; ext a b
    rw [Unique.eq_default a, Unique.eq_default b, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.one_apply_eq, Matrix.of_apply]; exact mul_inv_cancel₀ hS_pos.ne'
  have hgain : (fun i (_ : nz) ↦ (biermanScalarUpdate (H default) (R default default) U d).2.2 i) =
      kalmanFilterGain H R P := by
    ext i j
    rw [Unique.eq_default j, kalmanFilterGain_eq_mul_inv_kalmanInnovCov, Matrix.mul_apply,
      Fintype.sum_unique]
    change (biermanScalarUpdate (H default) (R default default) U d).2.2 i =
      (P * Hᵀ) i default * S⁻¹ default default
    rw [biermanScalarUpdate_gain_eq, hS_inv, Matrix.of_apply, ← hS_eq, Pi.smul_apply, smul_eq_mul,
      mul_comm]; congr 1
  have hP_symm : Pᵀ = P := by
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hcov : (biermanScalarUpdate (H default) (R default default) U d).1 *
        diagonal (biermanScalarUpdate (H default) (R default default) U d).2.1 *
        (biermanScalarUpdate (H default) (R default default) U d).1ᵀ =
      kalmanMeasUpdateCov H R P := by
    rw [biermanScalarUpdate_mul_diagonal_mul_transpose_of_pos (H default) U hr hd,
      kalmanMeasUpdateCov_eq_sub, ← hgain]
    let Kcol : Matrix (Fin n) nz ℝ :=
      Matrix.of fun i _ ↦ (biermanScalarUpdate (H default) (R default default) U d).2.2 i
    change P - (R default default + H default ⬝ᵥ (P *ᵥ H default))⁻¹ •
        vecMulVec (P *ᵥ H default) (P *ᵥ H default) = P - Kcol * H * P
    congr 1; ext i l
    have hHP : (H * P) default l = (P *ᵥ H default) l := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkl : P k l = P l k := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hP_symm l) k
      rw [hkl, mul_comm]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_unique]
    change (R default default + H default ⬝ᵥ (P *ᵥ H default))⁻¹ *
        ((P *ᵥ H default) i * (P *ᵥ H default) l) =
      (biermanScalarUpdate (H default) (R default default) U d).2.2 i * (H * P) default l
    rw [biermanScalarUpdate_gain_eq, Pi.smul_apply, smul_eq_mul, hHP, mul_assoc]
  exact ⟨hS_pos, hgain, hcov⟩

/-- Specialization of `biermanScalarUpdate_kalmanMeasUpdateCov` to the canonical scalar measurement
coordinate type `Fin 1`. -/
theorem biermanScalarUpdate_kalmanMeasUpdateCov_fin_one {n : ℕ}
    (H : Matrix (Fin 1) (Fin n) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (hr : 0 < R 0 0) (hd : ∀ j, 0 ≤ d j) :
    0 < kalmanInnovCov H R (U * diagonal d * Uᵀ) 0 0 ∧
      (fun i (_ : Fin 1) ↦ (biermanScalarUpdate (H 0) (R 0 0) U d).2.2 i) =
        kalmanFilterGain H R (U * diagonal d * Uᵀ) ∧
      (biermanScalarUpdate (H 0) (R 0 0) U d).1 *
          diagonal (biermanScalarUpdate (H 0) (R 0 0) U d).2.1 *
          (biermanScalarUpdate (H 0) (R 0 0) U d).1ᵀ =
        kalmanMeasUpdateCov H R (U * diagonal d * Uᵀ) := by
  have h := @biermanScalarUpdate_kalmanMeasUpdateCov (Fin 1) inferInstance n H R U d hr hd
  have h0 : (0 : Fin 1) = default := Subsingleton.elim _ _
  have hgain_congr (f₁ f₂ : Fintype (Fin 1)) (d₁ d₂ : DecidableEq (Fin 1)) :
      @kalmanFilterGain (Fin n) (Fin 1) _ f₁ d₁ H R (U * diagonal d * Uᵀ) =
        @kalmanFilterGain (Fin n) (Fin 1) _ f₂ d₂ H R (U * diagonal d * Uᵀ) := by
    cases Subsingleton.elim f₁ f₂; cases Subsingleton.elim d₁ d₂; rfl
  refine ⟨by simpa only [h0] using h.1, ?_, ?_⟩
  · simp only [h0]; exact h.2.1.trans (hgain_congr _ _ _ _)
  · simp only [h0]; refine h.2.2.trans ?_; congr!

/-! ### Coupled Two-State Non-Diagonal Rational Verification -/

/-- Coupled two-state non-diagonal rational verification of Thornton's MWGS time update and
Bierman's scalar UD measurement update over any field $K$ of characteristic zero. -/
theorem thorntonBierman_coupled_two_state_example {K : Type*} [Field K] [CharZero K] :
    let W : Matrix (Fin 2) (Fin 3) K := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2
    let w : Fin 3 → K := ![1, 2, 1]
    let pred := thorntonMWGS w W
    let Utarget : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => (2 : K) / 3 | 1, 0 => 0 | 1, 1 => 1
    let Mtarget : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 4 | 0, 1 => 4 | 1, 0 => 4 | 1, 1 => 6
    let post := biermanScalarUpdate ![1, 0] (2 : K) pred.1 pred.2
    let Upost : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => (2 : K) / 5 | 1, 0 => 0 | 1, 1 => 1
    pred.1 = Utarget ∧ pred.1 ≠ 1 ∧ pred.2 = ![(4 : K) / 3, 6] ∧
      pred.1 * diagonal pred.2 * pred.1ᵀ = W * diagonal w * Wᵀ ∧
      W * diagonal w * Wᵀ = Mtarget ∧
      post.1 = Upost ∧ post.1 ≠ 1 ∧ post.2.1 = ![(4 : K) / 5, (10 : K) / 3] ∧
      post.2.2 = ![(2 : K) / 3, (2 : K) / 3] := by
  intro W w pred Utarget Mtarget post Upost
  have hd1 : thorntonPivotScalar w W = 6 := by
    simp only [thorntonPivotScalar_def, Fin.sum_univ_three, W, w, Fin.last]; norm_num
  have hu0 : thorntonOffDiagCol w W 0 = (2 : K) / 3 := by
    simp only [thorntonOffDiagCol_apply, hd1, Fin.sum_univ_three, W, w, Fin.last]; norm_num
  have hd0 : thorntonPivotScalar w (thorntonDeflate w W) = (4 : K) / 3 := by
    rw [thorntonPivotScalar_def, Fin.sum_univ_three]
    simp only [thorntonDeflate_apply, Fin.last_zero, hu0]
    simp only [W, w, Fin.last, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num
  have htri_of (c : K) : (Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => c | 1, 0 => 0 | 1, 1 => 1).IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp at hji ⊢,
      fun i ↦ by fin_cases i <;> rfl⟩
  set prev := thorntonMWGS w (thorntonDeflate w W)
  have hU_pred : pred.1 = Utarget :=
    (isUpperUnitriangular_thorntonMWGS w W).ext (htri_of _) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      change borderUpperRight prev.1 (thorntonOffDiagCol w W) 1 (Fin.castSucc 0) (Fin.last 1) = _
      rw [borderUpperRight_castSucc_last, hu0]; rfl
  have hU_pred_ne : pred.1 ≠ 1 := fun h1 ↦ by
    have h01 := congr_fun (congr_fun (hU_pred.symm.trans h1) 0) 1; simp [Utarget] at h01
  have hd_pred : pred.2 = ![(4 : K) / 3, 6] := by
    ext i; fin_cases i
    · change (Fin.snoc (α := fun _ ↦ K)
          (Fin.snoc (α := fun _ ↦ K) Fin.elim0 (thorntonPivotScalar w (thorntonDeflate w W)))
          (thorntonPivotScalar w W)) (Fin.castSucc (Fin.last 0)) = (4 : K) / 3
      rw [Fin.snoc_castSucc, Fin.snoc_last, hd0]
    · change (Fin.snoc (α := fun _ ↦ K) prev.2 (thorntonPivotScalar w W)) (Fin.last 1) = 6
      rw [Fin.snoc_last, hd1]
  have hM_eq : W * diagonal w * Wᵀ = Mtarget := by
    ext i j; rw [mul_diagonal_mul_transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [W, w, Mtarget] <;> norm_num
  have hrec : pred.1 * diagonal pred.2 * pred.1ᵀ = W * diagonal w * Wᵀ := by
    refine thorntonMWGS_mul_diagonal_mul_transpose w W fun i ↦ ?_
    rw [hd_pred]; fin_cases i <;> norm_num
  have hpost_eq : post = biermanScalarUpdate ![1, 0] (2 : K) Utarget ![(4 : K) / 3, 6] := by
    simp only [post, hU_pred, hd_pred]
  set f : Fin 2 → K := Utargetᵀ *ᵥ ![1, 0]
  set v : Fin 2 → K := fun j ↦ ![(4 : K) / 3, 6] j * f j
  set carry := biermanCarry f v (2 : K) Utarget
  have hf : f = ![1, (2 : K) / 3] := by
    ext i; simp only [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases i <;> simp [Utarget]
  have hv : v = ![(4 : K) / 3, 4] := by
    ext i; fin_cases i
    · simp [v, hf]
    · simp [v, hf]; norm_num
  have hc0 : carry 0 = (2, 0) := rfl
  have hc1 : carry 1 = ((10 : K) / 3, ![(4 : K) / 3, 0]) := by
    have h1 := biermanCarry_succ_of_lt f v (2 : K) Utarget (t := 0) (by omega)
    refine Prod.ext ?_ ?_
    · change (biermanCarry f v 2 Utarget 1).1 = _; rw [h1, biermanCarry_zero, hf, hv]; norm_num
    · ext i; change (biermanCarry f v 2 Utarget 1).2 i = _
      rw [h1, biermanCarry_zero, hv]; fin_cases i <;> simp [Utarget]
  have hc2 : carry 2 = (6, ![4, 4]) := by
    have h2 := biermanCarry_succ_of_lt f v (2 : K) Utarget (t := 1) (by omega)
    refine Prod.ext ?_ ?_
    · change (biermanCarry f v 2 Utarget 2).1 = _; rw [h2]; dsimp only
      change (carry 1).1 + f 1 * v 1 = 6; rw [hc1, hf, hv]; norm_num
    · ext i; change (biermanCarry f v 2 Utarget 2).2 i = _; rw [h2]; dsimp only
      change (carry 1).2 i + Utarget i 1 * v 1 = _; rw [hc1, hv]
      fin_cases i
      · simp [Utarget]; norm_num
      · simp [Utarget]
  have hU_post : post.1 = Upost := by
    rw [hpost_eq]
    refine (isUpperUnitriangular_biermanScalarUpdate _ _ _ (htri_of _)).ext (htri_of _)
      fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    rw [biermanScalarUpdate_fst_apply]
    change Utarget 0 1 - (f 1 / (carry 1).1) * (carry 1).2 0 = Upost 0 1
    rw [hf, hc1]; simp [Utarget, Upost]; norm_num
  have hU_post_ne : post.1 ≠ 1 := fun h1 ↦ by
    have h01 := congr_fun (congr_fun (hU_post.symm.trans h1) 0) 1; simp [Upost] at h01
  have hd_post : post.2.1 = ![(4 : K) / 5, (10 : K) / 3] := by
    rw [hpost_eq]; ext j; fin_cases j <;> simp only [biermanScalarUpdate_snd_fst_apply]
    · change ![(4 : K) / 3, 6] 0 * (carry 0).1 / (carry 1).1 = _; rw [hc0, hc1]; norm_num
    · change ![(4 : K) / 3, 6] 1 * (carry 1).1 / (carry 2).1 = _; rw [hc1, hc2]; norm_num
  have hk_post : post.2.2 = ![(2 : K) / 3, (2 : K) / 3] := by
    rw [hpost_eq]; ext i; fin_cases i <;> simp only [biermanScalarUpdate_snd_snd_apply]
    · change (carry 2).2 0 / (carry 2).1 = _; rw [hc2]; norm_num
    · change (carry 2).2 1 / (carry 2).1 = _; rw [hc2]; norm_num
  exact ⟨hU_pred, hU_pred_ne, hd_pred, hrec, hM_eq, hU_post, hU_post_ne, hd_post, hk_post⟩

end BiermanTheorems

end ProbabilityTheory
