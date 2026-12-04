module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Statistics.HighDimensional.SparseRegression

/-!
# The General Welch Coherence Bound for Unit-Norm Dictionaries

Bounded column coherence (`Matrix.IsFrameCoherenceBounded`) for finite-dimensional column families
over any `RCLike` scalar field `𝕜`, the general Welch coherence lower bound
`((card J : ℝ) - card I) / ((card I : ℝ) * ((card J : ℝ) - 1)) ≤ μ ^ 2`
(`Matrix.IsFrameCoherenceBounded.welch_bound`, `Matrix.welch_bound_real`), the half-dimension
corollary `1 / (2 * (card I : ℝ)) ≤ μ ^ 2` for `2 * card I ≤ card J`
(`Matrix.IsFrameCoherenceBounded.inv_two_mul_card_le_sq`, `Matrix.welch_bound_half_dim_real`), and
concrete positive, equality-attaining, and negative witnesses.

## Main declarations

- Bounded coherence predicate and API (`Matrix`): `Matrix.IsFrameCoherenceBounded`,
  `Matrix.isFrameCoherenceBounded_def`, `Matrix.isFrameCoherenceBounded_iff`,
  `Matrix.IsFrameCoherenceBounded.nonneg`, `Matrix.IsFrameCoherenceBounded.norm_frameCol`,
  `Matrix.IsFrameCoherenceBounded.norm_frameCol_sq`,
  `Matrix.IsFrameCoherenceBounded.norm_inner_frameCol_le`,
  `Matrix.IsFrameCoherenceBounded.mono`, `Matrix.IsEquiangular.isFrameCoherenceBounded`,
  `Matrix.isFrameCoherenceBounded_real_iff`.
- General Welch bound and half-dimension corollary (`Matrix`):
  `Matrix.IsFrameCoherenceBounded.welch_bound`, `Matrix.welch_bound_real`,
  `Matrix.IsFrameCoherenceBounded.inv_two_mul_card_le_sq`, `Matrix.welch_bound_half_dim_real`.
- Sharpness and non-vacuity witnesses (`Matrix`): `Matrix.isFrameCoherenceBounded_one_fin_two`,
  `Matrix.welch_bound_eq_one_fin_two`, `Matrix.isFrameCoherenceBounded_allOnes_fin_one_two`,
  `Matrix.welch_bound_eq_allOnes_fin_one_two`, `Matrix.signedBasisFour`,
  `Matrix.isFrameCoherenceBounded_signedBasisFour`,
  `Matrix.not_isFrameCoherenceBounded_fin_two_four`,
  `Matrix.not_isFrameCoherenceBounded_zero_fin_two`,
  `Matrix.not_isFrameCoherenceBounded_allOnes_fin_one_two_half`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace Matrix

open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def)

/-! ### Bounded column coherence and real characterization -/

section CoherenceBounded

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I]

/-- A matrix `Φ : Matrix I J 𝕜` has column coherence bounded by `μ` if `0 ≤ μ`, every column
`frameCol Φ j` has unit `ℓ²` norm, and every pair of distinct columns satisfies
`‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ≤ μ`. -/
def IsFrameCoherenceBounded (Φ : Matrix I J 𝕜) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ (∀ j : J, ‖frameCol Φ j‖ = 1) ∧
    ∀ j k : J, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ≤ μ

/-- Definitional unfolding of `Matrix.IsFrameCoherenceBounded`. -/
theorem isFrameCoherenceBounded_def (Φ : Matrix I J 𝕜) (μ : ℝ) :
    IsFrameCoherenceBounded Φ μ = (0 ≤ μ ∧ (∀ j : J, ‖frameCol Φ j‖ = 1) ∧
      ∀ j k : J, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ≤ μ) := rfl

@[simp, grind =]
theorem isFrameCoherenceBounded_iff {Φ : Matrix I J 𝕜} {μ : ℝ} :
    IsFrameCoherenceBounded Φ μ ↔ 0 ≤ μ ∧ (∀ j : J, ‖frameCol Φ j‖ = 1) ∧
      ∀ j k : J, j ≠ k → ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ≤ μ := Iff.rfl

/-- Nonnegativity of the coherence bound `μ` in `Matrix.IsFrameCoherenceBounded`. -/
theorem IsFrameCoherenceBounded.nonneg {Φ : Matrix I J 𝕜} {μ : ℝ}
    (h : IsFrameCoherenceBounded Φ μ) : 0 ≤ μ := h.1

/-- Unit-norm condition for every column of a coherence-bounded matrix. -/
theorem IsFrameCoherenceBounded.norm_frameCol {Φ : Matrix I J 𝕜} {μ : ℝ}
    (h : IsFrameCoherenceBounded Φ μ) (j : J) : ‖frameCol Φ j‖ = 1 := h.2.1 j

/-- Unit squared-norm condition for every column of a coherence-bounded matrix. -/
theorem IsFrameCoherenceBounded.norm_frameCol_sq {Φ : Matrix I J 𝕜} {μ : ℝ}
    (h : IsFrameCoherenceBounded Φ μ) (j : J) : ‖frameCol Φ j‖ ^ 2 = 1 := by
  rw [h.norm_frameCol j, one_pow]

/-- Off-diagonal inner-product bound for distinct columns of a coherence-bounded matrix. -/
theorem IsFrameCoherenceBounded.norm_inner_frameCol_le {Φ : Matrix I J 𝕜} {μ : ℝ}
    (h : IsFrameCoherenceBounded Φ μ) {j k : J} (hjk : j ≠ k) :
    ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ≤ μ := h.2.2 j k hjk

/-- Monotonicity of `Matrix.IsFrameCoherenceBounded` in the coherence bound `μ`. -/
theorem IsFrameCoherenceBounded.mono {Φ : Matrix I J 𝕜} {μ₁ μ₂ : ℝ}
    (h : IsFrameCoherenceBounded Φ μ₁) (hμ : μ₁ ≤ μ₂) : IsFrameCoherenceBounded Φ μ₂ :=
  ⟨h.nonneg.trans hμ, h.norm_frameCol, fun _ _ hjk ↦ (h.norm_inner_frameCol_le hjk).trans hμ⟩

/-- A `(1, a)`-equiangular matrix is `a`-coherence-bounded. -/
theorem IsEquiangular.isFrameCoherenceBounded {Φ : Matrix I J 𝕜} {a : ℝ}
    (h : IsEquiangular Φ 1 a) : IsFrameCoherenceBounded Φ a :=
  ⟨h.coherence_nonneg,
    fun j ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h.norm_frameCol_sq j),
    fun _ _ hjk ↦ (h.norm_inner_frameCol_of_ne hjk).le⟩

end CoherenceBounded

section RealCharacterization

variable {I J : Type*} [Fintype I]

private lemma norm_frameCol_sq_eq_vecL2NormSq (Φ : Matrix I J ℝ) (j : J) :
    ‖frameCol Φ j‖ ^ 2 = vecL2NormSq (fun i ↦ Φ i j) := by
  rw [EuclideanSpace.norm_sq_eq, vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma inner_frameCol_real_eq_dotProduct (Φ : Matrix I J ℝ) (j k : J) :
    ⟪frameCol Φ j, frameCol Φ k⟫_ℝ = dotProduct (fun i ↦ Φ i j) (fun i ↦ Φ i k) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Real-matrix characterization of `Matrix.IsFrameCoherenceBounded` via
`PaperLib.Matrix.vecL2NormSq` and `dotProduct`. -/
theorem isFrameCoherenceBounded_real_iff {Φ : Matrix I J ℝ} {μ : ℝ} :
    IsFrameCoherenceBounded Φ μ ↔ 0 ≤ μ ∧ (∀ j : J, vecL2NormSq (fun i ↦ Φ i j) = 1) ∧
      ∀ j k : J, j ≠ k → |dotProduct (fun i ↦ Φ i j) (fun i ↦ Φ i k)| ≤ μ := by
  rw [isFrameCoherenceBounded_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun j ↦ ?_
    rw [← norm_frameCol_sq_eq_vecL2NormSq]
    exact ⟨fun h ↦ by rw [h, one_pow],
      fun h ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)⟩
  · refine forall₂_congr fun j k ↦ imp_congr_right fun _ ↦ ?_
    rw [inner_frameCol_real_eq_dotProduct, Real.norm_eq_abs]

end RealCharacterization

/-! ### General Welch coherence bound and half-dimension corollary -/

section WelchBound

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I]

private lemma sum_sq_norm_inner_frameCol_eq [Fintype J] (Φ : Matrix I J 𝕜) :
    ∑ j : J, ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 =
      ∑ i₁ : I, ∑ i₂ : I, ‖∑ j : J, Φ i₁ j * star (Φ i₂ j)‖ ^ 2 := by
  let G : Matrix J J 𝕜 := Φᴴ * Φ
  let T : Matrix I I 𝕜 := Φ * Φᴴ
  have htr : (G * G).trace = (T * T).trace := by
    calc (G * G).trace = (Φᴴ * (Φ * Φᴴ * Φ)).trace := by simp only [G, Matrix.mul_assoc]
      _ = ((Φ * Φᴴ * Φ) * Φᴴ).trace := Matrix.trace_mul_comm Φᴴ (Φ * Φᴴ * Φ)
      _ = (T * T).trace := by simp only [T, Matrix.mul_assoc]
  have hG : (G * G).trace =
      ((∑ j : J, ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    have hexp : (G * G).trace = ∑ j : J, ∑ k : J, G j k * G k j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hexp, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (Φᴴ * Φ) j k * (Φᴴ * Φ) k j = _
    rw [← inner_frameCol_eq_conjTranspose_mul, ← inner_frameCol_eq_conjTranspose_mul,
      ← inner_conj_symm (frameCol Φ k) (frameCol Φ j), RCLike.mul_conj, ← RCLike.ofReal_pow]
  have hT : (T * T).trace =
      ((∑ i₁ : I, ∑ i₂ : I, ‖∑ j : J, Φ i₁ j * star (Φ i₂ j)‖ ^ 2 : ℝ) : 𝕜) := by
    have hexp : (T * T).trace = ∑ i₁ : I, ∑ i₂ : I, T i₁ i₂ * T i₂ i₁ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hexp, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    have hT12 : T i₁ i₂ = ∑ j : J, Φ i₁ j * star (Φ i₂ j) := by
      simp [T, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hT21 : T i₂ i₁ = conj (T i₁ i₂) := by
      rw [hT12, ← RCLike.star_def, star_sum]
      simp only [T, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', star_star]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hT21, RCLike.mul_conj, ← RCLike.ofReal_pow, hT12]
  rw [hG, hT, RCLike.ofReal_inj] at htr
  exact htr

/-- **General Welch coherence bound**: if `Φ : Matrix I J 𝕜` has coherence bounded by `μ` on a
nonempty ambient space `I` with `1 < Fintype.card J`, then
`(card J - card I) / (card I * (card J - 1)) ≤ μ ^ 2`. -/
theorem IsFrameCoherenceBounded.welch_bound [Nonempty I] [Fintype J]
    {Φ : Matrix I J 𝕜} {μ : ℝ} (h : IsFrameCoherenceBounded Φ μ) (hJ : 1 < Fintype.card J) :
    ((Fintype.card J : ℝ) - Fintype.card I) /
      ((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1)) ≤ μ ^ 2 := by
  classical
  let S : ℝ := ∑ j : J, ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2
  have hS_upper : S ≤ (Fintype.card J : ℝ) * (1 + ((Fintype.card J : ℝ) - 1) * μ ^ 2) := by
    have hrow (j : J) :
        (∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2) ≤
          1 + ((Fintype.card J : ℝ) - 1) * μ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hdiag : ‖⟪frameCol Φ j, frameCol Φ j⟫_𝕜‖ ^ 2 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, h.norm_frameCol_sq j,
          RCLike.ofReal_one, norm_one, one_pow]
      have hoff : ∑ k ∈ Finset.univ.erase j, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 ≤
          ((Fintype.card J : ℝ) - 1) * μ ^ 2 := by
        calc ∑ k ∈ Finset.univ.erase j, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2
            ≤ ∑ _k ∈ Finset.univ.erase j, μ ^ 2 :=
              Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (norm_nonneg _)
                (h.norm_inner_frameCol_le (Finset.ne_of_mem_erase hk).symm) 2
          _ = ((Fintype.card J - 1 : ℕ) : ℝ) * μ ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                nsmul_eq_mul]
          _ = ((Fintype.card J : ℝ) - 1) * μ ^ 2 := by
              rw [Nat.cast_sub (Nat.one_le_of_lt hJ), Nat.cast_one]
      linarith
    calc S = ∑ j : J, ∑ k : J, ‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 := rfl
      _ ≤ ∑ _j : J, (1 + ((Fintype.card J : ℝ) - 1) * μ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hrow j
      _ = (Fintype.card J : ℝ) * (1 + ((Fintype.card J : ℝ) - 1) * μ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS_diag : ∑ i : I, (∑ j : J, ‖Φ i j‖ ^ 2) ^ 2 ≤ S := by
    rw [show S = ∑ i₁ : I, ∑ i₂ : I, ‖∑ j : J, Φ i₁ j * star (Φ i₂ j)‖ ^ 2 from
      sum_sq_norm_inner_frameCol_eq Φ]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiag_eq : (∑ j : J, ‖Φ i j‖ ^ 2) ^ 2 =
        ‖∑ j : J, Φ i j * star (Φ i j)‖ ^ 2 := by
      have hsum : (∑ j : J, Φ i j * star (Φ i j)) = ((∑ j : J, ‖Φ i j‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
      rw [hsum, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hdiag_eq]
    exact Finset.single_le_sum (f := fun i₂ : I ↦ ‖∑ j : J, Φ i j * star (Φ i₂ j)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have htotal : ∑ i : I, ∑ j : J, ‖Φ i j‖ ^ 2 = (Fintype.card J : ℝ) := by
    rw [Finset.sum_comm]
    have hcol (j : J) : ∑ i : I, ‖Φ i j‖ ^ 2 = 1 := by
      have hnorm := h.norm_frameCol_sq j
      rwa [EuclideanSpace.norm_sq_eq] at hnorm
    simp_rw [hcol]
    simp [Finset.card_univ]
  have hcs : (Fintype.card J : ℝ) ^ 2 ≤
      (Fintype.card I : ℝ) * ∑ i : I, (∑ j : J, ‖Φ i j‖ ^ 2) ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ∑ j : J, ‖Φ i j‖ ^ 2)
    simpa [htotal, Finset.card_univ] using hsq
  have hcomb : (Fintype.card J : ℝ) ^ 2 ≤
      (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) * (1 + ((Fintype.card J : ℝ) - 1) * μ ^ 2)) :=
    hcs.trans ((mul_le_mul_of_nonneg_left (hS_diag.trans hS_upper) (Nat.cast_nonneg _)))
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card J := by exact_mod_cast hJ
    linarith
  have hn : (0 : ℝ) < Fintype.card J := by linarith
  have hmul : (Fintype.card J : ℝ) * (Fintype.card J : ℝ) ≤
      (Fintype.card J : ℝ) * ((Fintype.card I : ℝ) +
        (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) * μ ^ 2) := by
    linarith
  have hred := le_of_mul_le_mul_left hmul hn
  exact (div_le_iff₀ (mul_pos hd hn1)).mpr (by linarith)

/-- **Half-dimension Welch coherence bound**: if `Φ : Matrix I J 𝕜` has coherence bounded by `μ`
with `[Nonempty I]`, `1 < Fintype.card J`, and `2 * Fintype.card I ≤ Fintype.card J`, then
`1 / (2 * Fintype.card I) ≤ μ ^ 2`. -/
theorem IsFrameCoherenceBounded.inv_two_mul_card_le_sq [Nonempty I] [Fintype J]
    {Φ : Matrix I J 𝕜} {μ : ℝ} (h : IsFrameCoherenceBounded Φ μ) (hJ : 1 < Fintype.card J)
    (hdim : 2 * Fintype.card I ≤ Fintype.card J) :
    1 / (2 * (Fintype.card I : ℝ)) ≤ μ ^ 2 := by
  have hd : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card J := by exact_mod_cast hJ
    linarith
  have hdimR : (2 : ℝ) * Fintype.card I ≤ Fintype.card J := by exact_mod_cast hdim
  have hfrac : 1 / (2 * (Fintype.card I : ℝ)) ≤
      ((Fintype.card J : ℝ) - Fintype.card I) /
        ((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos hd hn1)]
    have hnonneg : 0 ≤ (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 2 * Fintype.card I + 1) :=
      mul_nonneg hd.le (by linarith)
    linarith
  exact hfrac.trans (h.welch_bound hJ)

end WelchBound

section RealWelchBound

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

/-- Unbundled real-matrix form of the general Welch coherence bound. Nonnegativity `0 ≤ μ`
follows automatically from `1 < Fintype.card J`. -/
theorem welch_bound_real {Φ : Matrix I J ℝ} {μ : ℝ} (hJ : 1 < Fintype.card J)
    (hunit : ∀ j : J, vecL2NormSq (fun i ↦ Φ i j) = 1)
    (hcoh : ∀ j k : J, j ≠ k → |dotProduct (fun i ↦ Φ i j) (fun i ↦ Φ i k)| ≤ μ) :
    ((Fintype.card J : ℝ) - Fintype.card I) /
      ((Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1)) ≤ μ ^ 2 := by
  have hJn : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  obtain ⟨j, k, hjk⟩ := exists_pair_ne J
  have hμ : 0 ≤ μ := (abs_nonneg _).trans (hcoh j k hjk)
  exact (isFrameCoherenceBounded_real_iff.mpr ⟨hμ, hunit, hcoh⟩).welch_bound hJ

/-- Unbundled real-matrix form of the half-dimension Welch coherence bound. -/
theorem welch_bound_half_dim_real {Φ : Matrix I J ℝ} {μ : ℝ} (hJ : 1 < Fintype.card J)
    (hdim : 2 * Fintype.card I ≤ Fintype.card J)
    (hunit : ∀ j : J, vecL2NormSq (fun i ↦ Φ i j) = 1)
    (hcoh : ∀ j k : J, j ≠ k → |dotProduct (fun i ↦ Φ i j) (fun i ↦ Φ i k)| ≤ μ) :
    1 / (2 * (Fintype.card I : ℝ)) ≤ μ ^ 2 := by
  have hJn : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  obtain ⟨j, k, hjk⟩ := exists_pair_ne J
  have hμ : 0 ≤ μ := (abs_nonneg _).trans (hcoh j k hjk)
  exact (isFrameCoherenceBounded_real_iff.mpr ⟨hμ, hunit, hcoh⟩).inv_two_mul_card_le_sq hJ hdim

end RealWelchBound

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- The `2 × 2` real identity matrix is `0`-coherence-bounded. -/
theorem isFrameCoherenceBounded_one_fin_two :
    IsFrameCoherenceBounded (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  rw [isFrameCoherenceBounded_real_iff]
  refine ⟨le_rfl, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases j <;> (rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num [Matrix.one_apply])
  · fin_cases j <;> fin_cases k <;> simp_all [dotProduct, Fin.sum_univ_two]

/-- The `2 × 2` real identity matrix attains equality `0 ^ 2 = (2 - 2) / (2 * (2 - 1))` in
`Matrix.IsFrameCoherenceBounded.welch_bound`. -/
theorem welch_bound_eq_one_fin_two :
    IsFrameCoherenceBounded (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∧
      ((Fintype.card (Fin 2) : ℝ) - Fintype.card (Fin 2)) /
        ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1)) = (0 : ℝ) ^ 2 :=
  ⟨isFrameCoherenceBounded_one_fin_two, by norm_num⟩

/-- The `1 × 2` real all-ones matrix is `1`-coherence-bounded. -/
theorem isFrameCoherenceBounded_allOnes_fin_one_two :
    IsFrameCoherenceBounded (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))) 1 := by
  rw [isFrameCoherenceBounded_real_iff]
  refine ⟨zero_le_one, fun j ↦ ?_, fun j k _ ↦ ?_⟩
  · fin_cases j <;> norm_num [vecL2NormSq_def]
  · simp [dotProduct]

/-- The `1 × 2` real all-ones matrix attains equality `1 ^ 2 = (2 - 1) / (1 * (2 - 1))` in
`Matrix.IsFrameCoherenceBounded.welch_bound`. -/
theorem welch_bound_eq_allOnes_fin_one_two :
    IsFrameCoherenceBounded (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))) 1 ∧
      ((Fintype.card (Fin 2) : ℝ) - Fintype.card (Fin 1)) /
        ((Fintype.card (Fin 1) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1)) = (1 : ℝ) ^ 2 :=
  ⟨isFrameCoherenceBounded_allOnes_fin_one_two, by norm_num⟩

/-- The `2 × 4` real matrix with columns `e₀, -e₀, e₁, -e₁`. -/
def signedBasisFour : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j.val / 2 = i.val then (if j.val % 2 = 0 then 1 else -1) else 0

/-- Definitional unfolding of `Matrix.signedBasisFour`. -/
theorem signedBasisFour_def :
    signedBasisFour = Matrix.of (fun (i : Fin 2) (j : Fin 4) ↦
      if j.val / 2 = i.val then (if j.val % 2 = 0 then (1 : ℝ) else -1) else 0) := rfl

@[simp, grind =]
theorem signedBasisFour_apply (i : Fin 2) (j : Fin 4) :
    signedBasisFour i j =
      if j.val / 2 = i.val then (if j.val % 2 = 0 then 1 else -1) else 0 := rfl

/-- The `2 × 4` signed coordinate matrix is `1`-coherence-bounded, witnessing the half-dimension
regime `2 * card (Fin 2) ≤ card (Fin 4)` on a `Nontrivial` ambient space. -/
theorem isFrameCoherenceBounded_signedBasisFour :
    IsFrameCoherenceBounded signedBasisFour 1 := by
  rw [isFrameCoherenceBounded_real_iff]
  refine ⟨zero_le_one, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases j <;> (rw [vecL2NormSq_def, Fin.sum_univ_two]; norm_num)
  · fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | (rw [dotProduct, Fin.sum_univ_two]; norm_num)

/-- No `2 × 4` real matrix can be `(1 / 3)`-coherence-bounded, illustrating
`Matrix.IsFrameCoherenceBounded.inv_two_mul_card_le_sq`. -/
theorem not_isFrameCoherenceBounded_fin_two_four (Φ : Matrix (Fin 2) (Fin 4) ℝ) :
    ¬ IsFrameCoherenceBounded Φ (1 / 3) := by
  intro h
  have hle := h.inv_two_mul_card_le_sq (by norm_num) (by norm_num)
  norm_num at hle

/-- The `2 × 2` real zero matrix fails `Matrix.IsFrameCoherenceBounded` for every `μ : ℝ`. -/
theorem not_isFrameCoherenceBounded_zero_fin_two (μ : ℝ) :
    ¬ IsFrameCoherenceBounded (0 : Matrix (Fin 2) (Fin 2) ℝ) μ := by
  intro h
  have hunit := (isFrameCoherenceBounded_real_iff.mp h).2.1 0
  simp [vecL2NormSq_def] at hunit

/-- The `1 × 2` real all-ones matrix has unit columns yet is not `(1 / 2)`-coherence-bounded. -/
theorem not_isFrameCoherenceBounded_allOnes_fin_one_two_half :
    ¬ IsFrameCoherenceBounded (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))) (1 / 2) := by
  intro h
  have hle := h.welch_bound (by norm_num)
  norm_num at hle

end Witnesses

end Matrix
