module

public import PaperLib.LinearAlgebra.Matrix.BlockPrimitivity
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.Ergodic
public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic

/-!
# Absolute Probability Vectors, Kolmogorov's Criterion, and Uniformly Positive Sequences

Extends `DobrushinBackward`, `BlockPrimitivity`, `PaperLib.Matrix.IsAbsProbSeq`
(`PaperLib.LinearAlgebra.Matrix.StochasticChain.Ergodic`), and `Matrix.IsProbVec` with
probability-simplex compactness, the Chatterjee–Seneta and Kolmogorov ergodicity criteria,
canonical absolute probability vectors and entrywise lower bounds for uniformly positive
row-stochastic sequences, constant primitive matrix specializations, and `Fin 2` witnesses.

## Main declarations

* `Matrix.isProbVec_iff_isProbDist`, `Matrix.isCompact_isProbVec`,
  `Matrix.exists_tendsto_subseq_isProbVec_seq`
* `Matrix.IsErgodicSeqWith`, `Matrix.IsErgodicSeqWith.isErgodicChain`,
  `Matrix.isErgodicChain_iff_exists_isErgodicSeqWith`,
  `Matrix.isErgodicChain_iff_tendsto_dobrushinCoeff`,
  `Matrix.isErgodicChain_iff_existsUnique_isAbsProbSeq`
* `Matrix.IsUniformlyPosRowStochSeq`, `Matrix.IsUniformlyPosRowStochSeq.hasUniformPosBlockProd`,
  `Matrix.isUniformlyPosRowStochSeq_of_rowStochastic_of_jointlyStronglyConnected`,
  `Matrix.exists_exp_bound_dobrushinCoeff_of_hasUniformPosBlockProd`,
  `Matrix.IsUniformlyPosRowStochSeq.tendsto_dobrushinCoeff_le_exp`,
  `Matrix.IsUniformlyPosRowStochSeq.isErgodicChain`,
  `Matrix.IsUniformlyPosRowStochSeq.existsUnique_isAbsProbSeq`, `Matrix.absProbVec`,
  `Matrix.absProbVec_eq_limitVec`, `Matrix.pow_le_absProbVec`,
  `Matrix.tendsto_backwardProd_absProbVec`, `Matrix.isUniformlyPosRowStochSeq_const_of_isPrimitive`,
  `Matrix.absProbVec_const_of_isPrimitive`, `Matrix.exists_exp_bound_pow_sub_of_isPrimitive`
* `Matrix.finTwoPeriodicSeq`, `Matrix.finTwoPeriodicSeq_properties`,
  `Matrix.finTwoIdSeq_sharpness_witness`
-/

public section

open Filter
open scoped Matrix Topology

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Probability vectors and simplex compactness -/

section ProbVec

variable {ι : Type*} [Fintype ι]

/-- Definitional equivalence between `Matrix.IsProbVec` and `ProbabilityTheory.IsProbDist`. -/
theorem isProbVec_iff_isProbDist {v : ι → ℝ} :
    IsProbVec v ↔ ProbabilityTheory.IsProbDist v :=
  Iff.rfl

/-- Every coordinate of a probability vector belongs to `[0, 1]`. -/
theorem IsProbVec.mem_Icc {v : ι → ℝ} (hv : IsProbVec v) (i : ι) : v i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hv.nonneg i, hv.le_one i⟩

/-- Every standard basis vector `Pi.single i (1 : ℝ)` is a probability vector. -/
theorem isProbVec_single [DecidableEq ι] (i : ι) : IsProbVec (Pi.single i (1 : ℝ)) :=
  ⟨fun j ↦ by by_cases h : j = i <;> [(subst h; simp); simp [Pi.single_eq_of_ne h]], by simp⟩

/-- On a nonempty finite index type, the uniform vector `(card ι)⁻¹` is a probability vector. -/
theorem isProbVec_uniform [Nonempty ι] : IsProbVec (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) :=
  ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul]⟩

/-- Every row of a row-stochastic matrix is a probability vector. -/
theorem isProbVec_row_of_mem_rowStochastic [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (i : ι) : IsProbVec (P i) :=
  ⟨fun _ ↦ nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP i⟩

/-- The set of probability vectors `{v : ι → ℝ | IsProbVec v}` is compact. -/
theorem isCompact_isProbVec : IsCompact {v : ι → ℝ | IsProbVec v} := by
  have hset : {v : ι → ℝ | IsProbVec v} =
      (⋂ i : ι, {v : ι → ℝ | 0 ≤ v i}) ∩ {v : ι → ℝ | ∑ i : ι, v i = 1} := by
    ext v; simp [isProbVec_iff]
  have hclosed : IsClosed {v : ι → ℝ | IsProbVec v} := by
    rw [hset]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed
    fun v hv i _ ↦ hv.mem_Icc i

/-- Sequential compactness (Tychonoff diagonal extraction) for sequences of probability-vector
sequences in `ℕ → {v : ι → ℝ // IsProbVec v}`. -/
theorem exists_tendsto_subseq_isProbVec_seq (μ : ℕ → ℕ → {v : ι → ℝ // IsProbVec v}) :
    ∃ (ν : ℕ → {v : ι → ℝ // IsProbVec v}) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun m ↦ μ (φ m)) atTop (𝓝 ν) := by
  let : CompactSpace {v : ι → ℝ // IsProbVec v} :=
    isCompact_iff_compactSpace.mp isCompact_isProbVec
  exact CompactSpace.tendsto_subseq μ

end ProbVec

/-! ### 2. Ergodic sequences and absolute probability vectors -/

section ErgodicAndAbsProbDefs

section WithDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sequence `P : ℕ → Matrix ι ι ℝ` is ergodic with limiting probability vector sequence
`v : ℕ → ι → ℝ` if each `P t` is row-stochastic, each `v t₀` is a probability vector, and
`backwardProd P t t₀` converges as `t → ∞` to the rank-one constant-row matrix with rows
`v t₀`. -/
def IsErgodicSeqWith (P : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) : Prop :=
  (∀ t, P t ∈ rowStochastic ℝ ι) ∧ (∀ t₀, IsProbVec (v t₀)) ∧
    ∀ t₀, Tendsto (fun t ↦ backwardProd P t t₀) atTop (𝓝 (Matrix.of fun _ j ↦ v t₀ j))

theorem isErgodicSeqWith_def (P : ℕ → Matrix ι ι ℝ) (v : ℕ → ι → ℝ) :
    IsErgodicSeqWith P v ↔ (∀ t, P t ∈ rowStochastic ℝ ι) ∧ (∀ t₀, IsProbVec (v t₀)) ∧
      ∀ t₀, Tendsto (fun t ↦ backwardProd P t t₀) atTop
        (𝓝 (Matrix.of fun _ j ↦ v t₀ j)) := Iff.rfl

@[simp, grind =]
theorem isErgodicSeqWith_iff {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ} :
    IsErgodicSeqWith P v ↔ (∀ t, P t ∈ rowStochastic ℝ ι) ∧ (∀ t₀, IsProbVec (v t₀)) ∧
      ∀ t₀, Tendsto (fun t ↦ backwardProd P t t₀) atTop
        (𝓝 (Matrix.of fun _ j ↦ v t₀ j)) := Iff.rfl

/-- Every matrix in an ergodic sequence is row-stochastic. -/
theorem IsErgodicSeqWith.mem_rowStochastic {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (h : IsErgodicSeqWith P v) (t : ℕ) : P t ∈ rowStochastic ℝ ι := h.1 t

/-- Every limiting vector `v t₀` of an ergodic sequence is a probability vector. -/
theorem IsErgodicSeqWith.isProbVec {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (h : IsErgodicSeqWith P v) (t₀ : ℕ) : IsProbVec (v t₀) := h.2.1 t₀

/-- Backward products converge to the constant-row matrix with rows `v t₀`. -/
theorem IsErgodicSeqWith.tendsto {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (h : IsErgodicSeqWith P v) (t₀ : ℕ) :
    Tendsto (fun t ↦ backwardProd P t t₀) atTop (𝓝 (Matrix.of fun _ j ↦ v t₀ j)) := h.2.2 t₀

/-- Entrywise convergence of backward products along an ergodic sequence. -/
theorem IsErgodicSeqWith.tendsto_apply {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (h : IsErgodicSeqWith P v) (t₀ : ℕ) (i j : ι) :
    Tendsto (fun t ↦ backwardProd P t t₀ i j) atTop (𝓝 (v t₀ j)) := by
  simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h.tendsto t₀) i) j)

/-- Witnessing `IsErgodicSeqWith P v` implies `PaperLib.Matrix.IsErgodicChain P`. -/
theorem IsErgodicSeqWith.isErgodicChain {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (h : IsErgodicSeqWith P v) : IsErgodicChain P := by
  refine ⟨h.mem_rowStochastic, fun t₀ ↦ ⟨v t₀, h.isProbVec t₀, ?_⟩⟩
  have heq : vecMulVec (1 : ι → ℝ) (v t₀) = Matrix.of fun _ j ↦ v t₀ j := by
    ext i j; simp [vecMulVec_apply]
  simpa only [heq] using h.tendsto t₀

/-- Every ergodic stochastic chain `P` satisfies `IsErgodicSeqWith P h.limitVec`. -/
theorem IsErgodicChain.isErgodicSeqWith_limitVec {P : ℕ → Matrix ι ι ℝ}
    (h : IsErgodicChain P) : IsErgodicSeqWith P h.limitVec := by
  refine ⟨h.mem_rowStochastic, h.isProbDist_limitVec, fun t₀ ↦ ?_⟩
  have heq : vecMulVec (1 : ι → ℝ) (h.limitVec t₀) = Matrix.of fun _ j ↦ h.limitVec t₀ j := by
    ext i j; simp [vecMulVec_apply]
  simpa only [heq] using h.tendsto_backwardProd t₀

/-- Equivalence between `PaperLib.Matrix.IsErgodicChain P` and existence of an explicit limiting
sequence `v` satisfying `IsErgodicSeqWith P v`. -/
theorem isErgodicChain_iff_exists_isErgodicSeqWith {P : ℕ → Matrix ι ι ℝ} :
    IsErgodicChain P ↔ ∃ v, IsErgodicSeqWith P v :=
  ⟨fun h ↦ ⟨h.limitVec, Matrix.IsErgodicChain.isErgodicSeqWith_limitVec h⟩,
    fun ⟨_, hv⟩ ↦ hv.isErgodicChain⟩

/-- Limiting sequences for `IsErgodicSeqWith` are unique on a nonempty finite index type. -/
theorem IsErgodicSeqWith.eq [Nonempty ι] {P : ℕ → Matrix ι ι ℝ} {v v' : ℕ → ι → ℝ}
    (hv : IsErgodicSeqWith P v) (hv' : IsErgodicSeqWith P v') : v = v' := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext t₀ j
  exact tendsto_nhds_unique (hv.tendsto_apply t₀ i₀ j) (hv'.tendsto_apply t₀ i₀ j)

end WithDecidable

section ErgodicToAbsProb

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Every limiting vector sequence of an ergodic sequence is an absolute probability sequence. -/
theorem IsErgodicSeqWith.isAbsProbSeq {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (h : IsErgodicSeqWith P v) : IsAbsProbSeq P v := by
  refine ⟨h.isProbVec, fun t₀ ↦ ?_⟩
  have hmul : Tendsto (fun t ↦ backwardProd P t (t₀ + 1) * P t₀) atTop
      (𝓝 ((Matrix.of fun _ j ↦ v (t₀ + 1) j) * P t₀)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp (h.tendsto (t₀ + 1))
  have hshift : Tendsto (fun t ↦ backwardProd P t t₀) atTop
      (𝓝 ((Matrix.of fun _ j ↦ v (t₀ + 1) j) * P t₀)) := by
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (t₀ + 1)] with t ht
    rw [← backwardProd_step_right (Nat.lt_of_succ_le ht)]
  have hmat_eq : (Matrix.of fun _ j ↦ v t₀ j) = (Matrix.of fun _ j ↦ v (t₀ + 1) j) * P t₀ :=
    tendsto_nhds_unique (h.tendsto t₀) hshift
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext j
  simpa [Matrix.mul_apply, vecMul, dotProduct] using (congrFun (congrFun hmat_eq i₀) j).symm

end ErgodicToAbsProb

end ErgodicAndAbsProbDefs

/-! ### 3. Chatterjee–Seneta criterion -/

section ChatterjeeSeneta

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Dobrushin's ergodicity coefficient `dobrushinCoeff : Matrix ι ι ℝ → ℝ` is continuous. -/
theorem continuous_dobrushinCoeff : Continuous (dobrushinCoeff : Matrix ι ι ℝ → ℝ) := by
  change Continuous fun P : Matrix ι ι ℝ ↦ dobrushinCoeff P
  simp_rw [dobrushinCoeff_def]
  refine continuous_const.sub (Continuous.finset_inf'_apply Finset.univ_nonempty fun xy _ ↦ ?_)
  exact continuous_finsetSum _ fun z _ ↦
    ((continuous_apply z).comp (continuous_apply xy.1)).min
      ((continuous_apply z).comp (continuous_apply xy.2))

variable [DecidableEq ι]

/-- Along an ergodic sequence, Dobrushin's coefficient of `backwardProd P t t₀` tends to `0`. -/
theorem IsErgodicSeqWith.tendsto_dobrushinCoeff {P : ℕ → Matrix ι ι ℝ} {v : ℕ → ι → ℝ}
    (h : IsErgodicSeqWith P v) (t₀ : ℕ) :
    Tendsto (fun t ↦ dobrushinCoeff (backwardProd P t t₀)) atTop (𝓝 0) := by
  have hM_sto : (Matrix.of fun _ j ↦ v t₀ j) ∈ rowStochastic ℝ ι :=
    mem_rowStochastic_iff_sum.mpr ⟨fun _ j ↦ (h.isProbVec t₀).nonneg j,
      fun _ ↦ (h.isProbVec t₀).sum_eq_one⟩
  have hd0 : dobrushinCoeff (Matrix.of fun _ j ↦ v t₀ j) = 0 :=
    (dobrushinCoeff_eq_zero_iff hM_sto).mpr ⟨v t₀, rfl⟩
  simpa [Function.comp_def, hd0] using (continuous_dobrushinCoeff.tendsto _).comp (h.tendsto t₀)

private lemma backwardProd_col_inf_monotone {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ t, P t ∈ rowStochastic ℝ ι) (t₀ : ℕ) (j : ι) :
    Monotone fun t ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ backwardProd P t t₀ i j) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rcases lt_or_ge t t₀ with ht | ht
  · rw [backwardProd_of_le (by omega), backwardProd_of_le (by omega)]
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [backwardProd_succ_left ht, Matrix.mul_apply]
    set m := Finset.univ.inf' Finset.univ_nonempty (fun k ↦ backwardProd P t t₀ k j)
    calc m = ∑ k : ι, P t i k * m := by
          rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic (hP t) i, one_mul]
      _ ≤ ∑ k : ι, P t i k * backwardProd P t t₀ k j :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le (fun k ↦ backwardProd P t t₀ k j) (Finset.mem_univ k))
            (nonneg_of_mem_rowStochastic (hP t))

/-- **Chatterjee–Seneta criterion**: a row-stochastic sequence `P` is ergodic if and only if
for every starting time `t₀`, `dobrushinCoeff (backwardProd P t t₀) → 0` as `t → ∞`. -/
theorem isErgodicChain_iff_tendsto_dobrushinCoeff {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ t, P t ∈ rowStochastic ℝ ι) :
    IsErgodicChain P ↔
      ∀ t₀, Tendsto (fun t ↦ dobrushinCoeff (backwardProd P t t₀)) atTop (𝓝 0) := by
  rw [isErgodicChain_iff_exists_isErgodicSeqWith]
  constructor
  · rintro ⟨v, hv⟩ t₀; exact hv.tendsto_dobrushinCoeff t₀
  · intro hd
    let v : ℕ → ι → ℝ := fun t₀ j ↦
      ⨆ t : ℕ, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ backwardProd P t t₀ i j)
    have hconv : ∀ t₀ i j, Tendsto (fun t ↦ backwardProd P t t₀ i j) atTop (𝓝 (v t₀ j)) := by
      intro t₀ i j
      let m : ℕ → ℝ := fun t ↦
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ backwardProd P t t₀ k j)
      let M : ℕ → ℝ := fun t ↦
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ backwardProd P t t₀ k j)
      have hm_bdd : BddAbove (Set.range m) := ⟨1, by
        rintro _ ⟨t, rfl⟩; obtain ⟨k₀⟩ := ‹Nonempty ι›
        exact (Finset.inf'_le (fun k ↦ backwardProd P t t₀ k j) (Finset.mem_univ k₀)).trans
          (le_one_of_mem_rowStochastic (backwardProd_mem_rowStochastic hP t t₀))⟩
      have hm_lim : Tendsto m atTop (𝓝 (v t₀ j)) :=
        tendsto_atTop_ciSup (backwardProd_col_inf_monotone hP t₀ j) hm_bdd
      have hosc : ∀ t, M t - m t ≤ 2 * dobrushinCoeff (backwardProd P t t₀) := fun t ↦ by
        obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k ↦ backwardProd P t t₀ k j)
        obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun k ↦ backwardProd P t t₀ k j)
        calc M t - m t = backwardProd P t t₀ i₁ j - backwardProd P t t₀ i₂ j := by rw [← hi₁, ← hi₂]
          _ ≤ |backwardProd P t t₀ i₁ j - backwardProd P t t₀ i₂ j| := le_abs_self _
          _ ≤ ∑ k : ι, |backwardProd P t t₀ i₁ k - backwardProd P t t₀ i₂ k| :=
              Finset.single_le_sum
                (f := fun k : ι ↦ |backwardProd P t t₀ i₁ k - backwardProd P t t₀ i₂ k|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          _ ≤ 2 * dobrushinCoeff (backwardProd P t t₀) :=
              sum_abs_sub_le_two_mul_dobrushinCoeff (backwardProd_mem_rowStochastic hP t t₀) i₁ i₂
      have hbd : ∀ t, ‖backwardProd P t t₀ i j - v t₀ j‖ ≤
          2 * dobrushinCoeff (backwardProd P t t₀) + ‖m t - v t₀ j‖ := fun t ↦ by
        have hm_le : m t ≤ backwardProd P t t₀ i j :=
          Finset.inf'_le (fun k ↦ backwardProd P t t₀ k j) (Finset.mem_univ i)
        have hle_M : backwardProd P t t₀ i j ≤ M t :=
          Finset.le_sup' (fun k ↦ backwardProd P t t₀ k j) (Finset.mem_univ i)
        have htri : |backwardProd P t t₀ i j - v t₀ j| ≤
            |backwardProd P t t₀ i j - m t| + |m t - v t₀ j| := by
          simpa using abs_sub_le (backwardProd P t t₀ i j) (m t) (v t₀ j)
        rw [abs_of_nonneg (sub_nonneg.mpr hm_le)] at htri
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hosc t, hle_M]
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd
        (by simpa using ((hd t₀).const_mul 2).add (tendsto_iff_norm_sub_tendsto_zero.mp hm_lim)))
    refine ⟨v, hP, fun t₀ ↦ ?_, fun t₀ ↦ tendsto_pi_nhds.mpr fun i ↦
      tendsto_pi_nhds.mpr fun j ↦ hconv t₀ i j⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun j ↦ ge_of_tendsto (hconv t₀ i₀ j) (Eventually.of_forall fun t ↦
      nonneg_of_mem_rowStochastic (backwardProd_mem_rowStochastic hP t t₀)), ?_⟩
    have hsum : Tendsto (fun t ↦ ∑ j : ι, backwardProd P t t₀ i₀ j) atTop (𝓝 (∑ j : ι, v t₀ j)) :=
      tendsto_finsetSum _ fun j _ ↦ hconv t₀ i₀ j
    have hconst : (fun t ↦ ∑ j : ι, backwardProd P t t₀ i₀ j) = fun _ ↦ (1 : ℝ) := funext
      fun t ↦ sum_row_of_mem_rowStochastic (backwardProd_mem_rowStochastic hP t t₀) i₀
    rw [hconst] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds

end ChatterjeeSeneta

/-! ### 4. Kolmogorov's theorem -/

section Kolmogorov

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Kolmogorov's theorem**: for a sequence `P` of row-stochastic matrices and a sequence `π` of
probability vectors, `IsErgodicSeqWith P π` holds if and only if `π` is the unique absolute
probability sequence for `P`. -/
theorem isErgodicSeqWith_iff_unique_isAbsProbSeq {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ t, P t ∈ rowStochastic ℝ ι) {π : ℕ → ι → ℝ} (hπ : ∀ t₀, IsProbVec (π t₀)) :
    IsErgodicSeqWith P π ↔ IsAbsProbSeq P π ∧ ∀ π', IsAbsProbSeq P π' → π' = π := by
  constructor
  · intro hErg
    have hchain := hErg.isErgodicChain
    refine ⟨hErg.isAbsProbSeq, fun π' hπ' ↦ ?_⟩
    exact (hchain.eq_limitVec_of_isAbsProbSeq hπ').trans
      (hchain.eq_limitVec_of_isAbsProbSeq hErg.isAbsProbSeq).symm
  · rintro ⟨_, huniq⟩
    refine ⟨hP, hπ, fun t₀ ↦ ?_⟩
    by_contra hnot
    classical
    have hnot' : ¬ ∀ i : ι, Tendsto (fun t ↦ (backwardProd P t t₀ i : ι → ℝ)) atTop
        (𝓝 (π t₀)) := fun h ↦
      hnot (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        tendsto_pi_nhds.mp (h i) j)
    push Not at hnot'
    obtain ⟨i₀, hi₀⟩ := hnot'
    rw [Metric.tendsto_atTop] at hi₀
    push Not at hi₀
    obtain ⟨ε, hε, hfreq⟩ := hi₀
    choose next hnext_ge hnext_dist using fun N : ℕ ↦ hfreq (max N (t₀ + 1))
    let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
    have hφ_gt : ∀ m, t₀ < φ m := fun m ↦ by
      cases m with
      | zero => exact lt_of_lt_of_le (Nat.lt_succ_self t₀) ((le_max_right 0 _).trans (hnext_ge 0))
      | succ m =>
        exact lt_of_lt_of_le (Nat.lt_succ_self t₀)
          ((le_max_right (φ m + 1) _).trans (hnext_ge (φ m + 1)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
      lt_of_lt_of_le (Nat.lt_succ_self (φ m)) ((le_max_left (φ m + 1) _).trans (hnext_ge (φ m + 1)))
    have hφ_dist : ∀ m, ε ≤ dist (backwardProd P (φ m) t₀ i₀) (π t₀) := fun m ↦ by
      cases m with | zero => exact hnext_dist 0 | succ m => exact hnext_dist (φ m + 1)
    let μ : ℕ → ℕ → {v : ι → ℝ // IsProbVec v} := fun m s ↦ by
      classical
      exact if s ≤ φ m then
        ⟨Pi.single i₀ (1 : ℝ) ᵥ* backwardProd P (φ m) s,
          PaperLib.ProbabilityTheory.IsProbDist.vecMul_of_mem_rowStochastic (isProbVec_single i₀)
            (backwardProd_mem_rowStochastic hP (φ m) s)⟩
      else ⟨Pi.single i₀ (1 : ℝ), isProbVec_single i₀⟩
    obtain ⟨ν₀, ψ, hψ_mono, hψ_lim⟩ := exists_tendsto_subseq_isProbVec_seq μ
    let ν : ℕ → ι → ℝ := fun s ↦ (ν₀ s).1
    have hν_lim : ∀ s, Tendsto (fun r ↦ (μ (ψ r) s).1) atTop (𝓝 (ν s)) := fun s ↦
      (continuous_subtype_val.tendsto (ν₀ s)).comp ((continuous_apply s).tendsto ν₀ |>.comp hψ_lim)
    have hν_abs : IsAbsProbSeq P ν := by
      refine ⟨fun s ↦ (ν₀ s).2, fun s ↦ ?_⟩
      have hcont_mul : Continuous fun v : ι → ℝ ↦ v ᵥ* P s :=
        continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
          (continuous_apply i).mul continuous_const
      have h1 : Tendsto (fun r ↦ (μ (ψ r) (s + 1)).1 ᵥ* P s) atTop (𝓝 (ν (s + 1) ᵥ* P s)) :=
        (hcont_mul.tendsto (ν (s + 1))).comp (hν_lim (s + 1))
      have h2 : Tendsto (fun r ↦ (μ (ψ r) (s + 1)).1 ᵥ* P s) atTop (𝓝 (ν s)) := by
        refine (hν_lim s).congr' ?_
        filter_upwards [eventually_ge_atTop (s + 1)] with r hr
        have hle1 : s + 1 ≤ φ (ψ r) := hr.trans ((hψ_mono.id_le r).trans (hφ_mono.id_le (ψ r)))
        have hle0 : s ≤ φ (ψ r) := Nat.le_of_succ_le hle1
        simp only [μ, hle0, hle1, ↓reduceIte, vecMul_vecMul]
        rw [← backwardProd_step_right (Nat.lt_of_succ_le hle1)]
      exact tendsto_nhds_unique h1 h2
    have hμ_t₀ : ∀ r, (μ (ψ r) t₀).1 = fun j ↦ backwardProd P (φ (ψ r)) t₀ i₀ j := fun r ↦ by
      have hle : t₀ ≤ φ (ψ r) := (hφ_gt (ψ r)).le
      ext j; simp [μ, hle]
    have hε_le : ε ≤ dist (ν t₀) (π t₀) := ge_of_tendsto
      ((continuous_id.dist continuous_const).tendsto (ν t₀) |>.comp (hν_lim t₀))
      (Eventually.of_forall fun r ↦ by
        simpa only [Function.comp_apply, id_eq, hμ_t₀ r] using hφ_dist (ψ r))
    rw [huniq ν hν_abs, dist_self] at hε_le; linarith

/-- Equivalence between `IsErgodicChain P` and existence-and-uniqueness of an absolute probability
sequence for a row-stochastic sequence `P`. -/
theorem isErgodicChain_iff_existsUnique_isAbsProbSeq {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ t, P t ∈ rowStochastic ℝ ι) :
    IsErgodicChain P ↔ ∃! π, IsAbsProbSeq P π := by
  constructor
  · exact fun h ↦ h.existsUnique_isAbsProbSeq
  · rintro ⟨π, hπ, huniq⟩
    exact ((isErgodicSeqWith_iff_unique_isAbsProbSeq hP hπ.isProbDist).mpr
      ⟨hπ, huniq⟩).isErgodicChain

end Kolmogorov

/-! ### 5. Uniformly positive row-stochastic sequences and constant primitive chains -/

section UniformlyPosRowStoch

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix sequence `P : ℕ → Matrix ι ι ℝ` is a **uniformly positive row-stochastic sequence**
if every `P t` is row-stochastic, positive entries of `P t` are uniformly bounded below by some
`p₀ > 0`, and there is a block length `T ≥ 1` such that `backwardProd P (t + T) t` has strictly
positive entries for every `t`. -/
def IsUniformlyPosRowStochSeq (P : ℕ → Matrix ι ι ℝ) : Prop :=
  (∀ t, P t ∈ rowStochastic ℝ ι) ∧
    (∃ p₀ > 0, ∀ t i j, 0 < P t i j → p₀ ≤ P t i j) ∧
    (∃ T ≥ 1, ∀ t i j, 0 < backwardProd P (t + T) t i j)

theorem isUniformlyPosRowStochSeq_def (P : ℕ → Matrix ι ι ℝ) :
    IsUniformlyPosRowStochSeq P ↔ (∀ t, P t ∈ rowStochastic ℝ ι) ∧
      (∃ p₀ > 0, ∀ t i j, 0 < P t i j → p₀ ≤ P t i j) ∧
      (∃ T ≥ 1, ∀ t i j, 0 < backwardProd P (t + T) t i j) := Iff.rfl

@[simp, grind =]
theorem isUniformlyPosRowStochSeq_iff {P : ℕ → Matrix ι ι ℝ} :
    IsUniformlyPosRowStochSeq P ↔ (∀ t, P t ∈ rowStochastic ℝ ι) ∧
      (∃ p₀ > 0, ∀ t i j, 0 < P t i j → p₀ ≤ P t i j) ∧
      (∃ T ≥ 1, ∀ t i j, 0 < backwardProd P (t + T) t i j) := Iff.rfl

/-- Every matrix in a uniformly positive row-stochastic sequence is row-stochastic. -/
theorem IsUniformlyPosRowStochSeq.mem_rowStochastic {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) (t : ℕ) : P t ∈ rowStochastic ℝ ι := hP.1 t

/-- Positive entries of a uniformly positive row-stochastic sequence share a uniform positive lower
bound `p₀ > 0`. -/
theorem IsUniformlyPosRowStochSeq.exists_pos_entry_bound {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) : ∃ p₀ > 0, ∀ t i j, 0 < P t i j → p₀ ≤ P t i j := hP.2.1

/-- A uniformly positive row-stochastic sequence admits a block length `T ≥ 1` for which all block
products `backwardProd P (t + T) t` are entrywise strictly positive. -/
theorem IsUniformlyPosRowStochSeq.exists_pos_block {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) :
    ∃ T ≥ 1, ∀ t i j, 0 < backwardProd P (t + T) t i j := hP.2.2

/-- Bridge to `BlockPrimitivity`: every `IsUniformlyPosRowStochSeq` sequence satisfies
`HasUniformPosBlockProd`. -/
theorem IsUniformlyPosRowStochSeq.hasUniformPosBlockProd {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) : HasUniformPosBlockProd P := by
  obtain ⟨p₀, hp₀, hlow⟩ := hP.exists_pos_entry_bound
  obtain ⟨T, hT, hblock⟩ := hP.exists_pos_block
  exact hasUniformPosBlockProd_of_exists_pos_of_backwardProd_pos
    (fun t _ _ ↦ nonneg_of_mem_rowStochastic (hP.mem_rowStochastic t)) hp₀ hlow hT hblock

/-- Uniform joint strong connectivity of a row-stochastic sequence with positive diagonal and a
uniform positive lower bound on positive entries implies `IsUniformlyPosRowStochSeq`. -/
theorem isUniformlyPosRowStochSeq_of_rowStochastic_of_jointlyStronglyConnected
    {P : ℕ → Matrix ι ι ℝ} (hsto : ∀ t, P t ∈ rowStochastic ℝ ι) (hdiag : ∀ t i, 0 < P t i i)
    (hp₀ : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ t i j, 0 < P t i j → p₀ ≤ P t i j)
    (hconn :
      PaperLib.Digraph.IsUniformlyJointlyStronglyConnected (fun t ↦ (P t).supportDigraph)) :
    IsUniformlyPosRowStochSeq P :=
  ⟨hsto, hp₀, exists_backwardProd_pos_of_isUniformlyJointlyStronglyConnected
    (fun t _ _ ↦ nonneg_of_mem_rowStochastic (hsto t)) hdiag hconn⟩

end Defs

section BlockContraction

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Quantitative exponential Dobrushin decay from uniform positive block products**:
for any row-stochastic sequence `P` satisfying `HasUniformPosBlockProd P`, there exist `C > 0` and
`lam ∈ Set.Ioo (0 : ℝ) 1` such that `dobrushinCoeff (backwardProd P t t₀) ≤ C * lam ^ (t - t₀)`
for all `t₀ ≤ t`. -/
theorem exists_exp_bound_dobrushinCoeff_of_hasUniformPosBlockProd {P : ℕ → Matrix ι ι ℝ}
    (hsto : ∀ t, P t ∈ rowStochastic ℝ ι) (hblock : HasUniformPosBlockProd P) :
    ∃ C > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t₀ t, t₀ ≤ t → dobrushinCoeff (backwardProd P t t₀) ≤ C * lam ^ (t - t₀) := by
  obtain ⟨γ, _, hγ_lt, T, hT, hblock_coeff⟩ :=
    exists_dobrushinCoeff_backwardProd_lt_one_of_hasUniformPosBlockProd hsto hblock
  set θ : ℝ := max (1 / 2 : ℝ) γ
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ_lt : θ < 1 := max_lt (by norm_num) hγ_lt
  have hq_bound : ∀ t₀ q : ℕ, dobrushinCoeff (backwardProd P (t₀ + q * T) t₀) ≤ θ ^ q := by
    intro t₀ q
    induction q with
    | zero => simpa using dobrushinCoeff_le_one (Submonoid.one_mem (rowStochastic ℝ ι))
    | succ q ih =>
      rw [show t₀ + (q + 1) * T = (t₀ + q * T) + T by ring, pow_succ']
      exact (dobrushinCoeff_backwardProd_le_mul hsto
        (by omega : t₀ ≤ t₀ + q * T) (by omega : t₀ + q * T ≤ (t₀ + q * T) + T)).trans
        (mul_le_mul ((hblock_coeff (t₀ + q * T)).trans (le_max_right _ _)) ih
          (dobrushinCoeff_nonneg (backwardProd_mem_rowStochastic hsto _ _)) hθ_pos.le)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  set lam : ℝ := θ ^ ((T : ℝ)⁻¹)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hθ_pos _
  have hlam_lt : lam < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt (inv_pos.mpr hT_pos)
  have hlam_pow : lam ^ T = θ := by
    change (θ ^ ((T : ℝ)⁻¹)) ^ T = θ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le, inv_mul_cancel₀ hT_pos.ne', Real.rpow_one]
  refine ⟨θ⁻¹, inv_pos.mpr hθ_pos, lam, ⟨hlam_pos, hlam_lt⟩, fun t₀ t ht ↦ ?_⟩
  set d := t - t₀
  set q := d / T
  set r := d % T
  have hd_eq : d = q * T + r := (Nat.div_add_mod' d T).symm
  have hr_lt : r < T := Nat.mod_lt d (by omega)
  have hstep1 : dobrushinCoeff (backwardProd P t t₀) ≤ θ ^ q := by
    calc dobrushinCoeff (backwardProd P t t₀)
        ≤ dobrushinCoeff (backwardProd P t (t₀ + q * T)) *
            dobrushinCoeff (backwardProd P (t₀ + q * T) t₀) :=
          dobrushinCoeff_backwardProd_le_mul hsto (by omega : t₀ ≤ t₀ + q * T) (by omega)
      _ ≤ 1 * θ ^ q :=
          mul_le_mul (dobrushinCoeff_le_one (backwardProd_mem_rowStochastic hsto _ _))
            (hq_bound t₀ q)
            (dobrushinCoeff_nonneg (backwardProd_mem_rowStochastic hsto _ _)) zero_le_one
      _ = θ ^ q := one_mul _
  have hstep2 : θ ^ q ≤ θ⁻¹ * lam ^ d := by
    have hpow_le : lam ^ (q * T + T) ≤ lam ^ d :=
      pow_le_pow_of_le_one hlam_pos.le hlam_lt.le (by omega)
    have hθ_eq : θ ^ q * θ = lam ^ (q * T + T) := by
      rw [← hlam_pow, pow_add, mul_comm q T, pow_mul]
    rw [← hθ_eq] at hpow_le
    exact (le_inv_mul_iff₀ hθ_pos).mpr (by simpa [mul_comm] using hpow_le)
  exact hstep1.trans hstep2

/-- **Quantitative Dobrushin decay under `IsUniformlyPosRowStochSeq`**:
if `IsUniformlyPosRowStochSeq P`, then `dobrushinCoeff (backwardProd P t t₀) ≤ C * lam ^ (t - t₀)`
for explicit constants `C > 0` and `lam ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem IsUniformlyPosRowStochSeq.tendsto_dobrushinCoeff_le_exp {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) :
    ∃ C > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t₀ t, t₀ ≤ t → dobrushinCoeff (backwardProd P t t₀) ≤ C * lam ^ (t - t₀) :=
  exists_exp_bound_dobrushinCoeff_of_hasUniformPosBlockProd
    hP.mem_rowStochastic hP.hasUniformPosBlockProd

/-- **Ergodicity of uniformly positive row-stochastic sequences**: every `P` satisfying
`IsUniformlyPosRowStochSeq P` is an ergodic stochastic chain `PaperLib.Matrix.IsErgodicChain P`. -/
theorem IsUniformlyPosRowStochSeq.isErgodicChain {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) : IsErgodicChain P := by
  obtain ⟨C, _, lam, ⟨hlam0, hlam1⟩, hbound⟩ := hP.tendsto_dobrushinCoeff_le_exp
  have hd_zero : ∀ t₀, Tendsto (fun t ↦ dobrushinCoeff (backwardProd P t t₀)) atTop (𝓝 0) := by
    intro t₀
    have hnorm : ∀ t ≥ t₀, ‖dobrushinCoeff (backwardProd P t t₀)‖ ≤ C * lam ^ (t - t₀) := by
      intro t ht
      rw [Real.norm_of_nonneg (dobrushinCoeff_nonneg
        (backwardProd_mem_rowStochastic hP.mem_rowStochastic t t₀))]
      exact hbound t₀ t ht
    have hlim : Tendsto (fun t ↦ C * lam ^ (t - t₀)) atTop (𝓝 0) :=
      (by simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul C
        : Tendsto (fun d : ℕ ↦ C * lam ^ d) atTop (𝓝 0)).comp (tendsto_sub_atTop_nat t₀)
    exact squeeze_zero_norm' (eventually_atTop.mpr ⟨t₀, hnorm⟩) hlim
  exact (isErgodicChain_iff_tendsto_dobrushinCoeff hP.mem_rowStochastic).mpr hd_zero

/-- **Unique absolute probability sequence under uniformly positive row-stochastic sequences**:
every `P` satisfying `IsUniformlyPosRowStochSeq P` admits a unique absolute probability
sequence `π`. -/
theorem IsUniformlyPosRowStochSeq.existsUnique_isAbsProbSeq {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) : ∃! π : ℕ → ι → ℝ, IsAbsProbSeq P π :=
  hP.isErgodicChain.existsUnique_isAbsProbSeq

/-- Canonical unique absolute probability sequence of a sequence `P` satisfying
`IsUniformlyPosRowStochSeq P`, given by `hP.isErgodicChain.limitVec`. -/
@[expose] noncomputable def absProbVec {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P) :
    ℕ → ι → ℝ :=
  hP.isErgodicChain.limitVec

/-- `absProbVec hP` coincides definitionally with `hP.isErgodicChain.limitVec`. -/
theorem absProbVec_eq_limitVec {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P) :
    absProbVec hP = hP.isErgodicChain.limitVec :=
  rfl

/-- The canonical sequence `absProbVec hP` satisfies `IsAbsProbSeq P`. -/
theorem absProbVec_spec {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P) :
    IsAbsProbSeq P (absProbVec hP) :=
  hP.isErgodicChain.isAbsProbSeq_limitVec

/-- Any absolute probability sequence for `P` coincides with `absProbVec hP`. -/
theorem absProbVec_eq {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P)
    {π : ℕ → ι → ℝ} (hπ : IsAbsProbSeq P π) : absProbVec hP = π :=
  (hP.isErgodicChain.eq_limitVec_of_isAbsProbSeq hπ).symm

/-- Every vector `absProbVec hP t` is a probability vector. -/
theorem isProbVec_absProbVec {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P) (t : ℕ) :
    IsProbVec (absProbVec hP t) :=
  (absProbVec_spec hP).isProbDist t

/-- One-step backward invariance `absProbVec hP (t + 1) ᵥ* P t = absProbVec hP t`. -/
@[simp]
theorem absProbVec_vecMul {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P) (t : ℕ) :
    absProbVec hP (t + 1) ᵥ* P t = absProbVec hP t :=
  (absProbVec_spec hP).vecMul_eq t

/-- Multi-step backward invariance `absProbVec hP t ᵥ* backwardProd P t t₀ = absProbVec hP t₀`
for `t₀ ≤ t`. -/
theorem absProbVec_vecMul_backwardProd {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P)
    {t₀ t : ℕ} (ht : t₀ ≤ t) :
    absProbVec hP t ᵥ* backwardProd P t t₀ = absProbVec hP t₀ :=
  (absProbVec_spec hP).vecMul_backwardProd ht

/-- **Uniform entrywise positivity of `absProbVec`**:
whenever `p₀ ≥ 0` bounds all positive entries of `P` from below and `backwardProd P (s + T) s` is
entrywise positive for every `s`, every coordinate of `absProbVec hP t` satisfies
`p₀ ^ T ≤ absProbVec hP t i`. -/
theorem pow_le_absProbVec {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P)
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hlow : ∀ s i j, 0 < P s i j → p₀ ≤ P s i j)
    {T : ℕ} (hblock : ∀ s i j, 0 < backwardProd P (s + T) s i j) (t : ℕ) (i : ι) :
    p₀ ^ T ≤ absProbVec hP t i := by
  have hP_nn : ∀ s i j, 0 ≤ P s i j := fun s i j ↦
    nonneg_of_mem_rowStochastic (hP.mem_rowStochastic s)
  have hstep := congrFun (absProbVec_vecMul_backwardProd hP (by omega : t ≤ t + T)) i
  rw [← hstep]
  simp only [vecMul, dotProduct]
  calc p₀ ^ T = (∑ k : ι, absProbVec hP (t + T) k) * p₀ ^ T := by
        rw [(isProbVec_absProbVec hP (t + T)).sum_eq_one, one_mul]
    _ = ∑ k : ι, absProbVec hP (t + T) k * p₀ ^ T := Finset.sum_mul _ _ _
    _ ≤ ∑ k : ι, absProbVec hP (t + T) k * backwardProd P (t + T) t k i := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
          ((isProbVec_absProbVec hP (t + T)).nonneg k)
        simpa [Nat.add_sub_cancel_left] using backwardProd_pos_ge_pow_of_pos_le
          hP_nn hp₀ hlow (Nat.le_add_right t T) (hblock t k i)

/-- `absProbVec hP` witnesses ergodicity of `P`: `IsErgodicSeqWith P (absProbVec hP)`. -/
theorem isErgodicSeqWith_absProbVec {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P) :
    IsErgodicSeqWith P (absProbVec hP) :=
  Matrix.IsErgodicChain.isErgodicSeqWith_limitVec hP.isErgodicChain

/-- **Ergodic convergence to `absProbVec`**: for any `t₀`, `backwardProd P t t₀` converges as
`t → ∞` to the rank-one matrix whose rows all equal `absProbVec hP t₀`. -/
theorem tendsto_backwardProd_absProbVec {P : ℕ → Matrix ι ι ℝ} (hP : IsUniformlyPosRowStochSeq P)
    (t₀ : ℕ) :
    Tendsto (fun t ↦ backwardProd P t t₀) atTop
      (𝓝 (Matrix.of fun _ j ↦ absProbVec hP t₀ j)) :=
  (isErgodicSeqWith_absProbVec hP).tendsto t₀

/-- Total-variation error bound between row `i` of `backwardProd P t t₀` and `absProbVec hP t₀`:
for `t₀ ≤ t`, `∑ j, |backwardProd P t t₀ i j - absProbVec hP t₀ j| ≤ 2 * dobrushinCoeff (...)`. -/
theorem sum_abs_backwardProd_sub_absProbVec_le {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) {t₀ t : ℕ} (ht : t₀ ≤ t) (i : ι) :
    ∑ j : ι, |backwardProd P t t₀ i j - absProbVec hP t₀ j| ≤
      2 * dobrushinCoeff (backwardProd P t t₀) := by
  let e : ι → ℝ := Pi.single i 1
  let u : ι → ℝ := e - absProbVec hP t
  have hu_sum : ∑ k : ι, u k = 0 := by
    simp [u, e, Finset.sum_sub_distrib, (isProbVec_absProbVec hP t).sum_eq_one]
  have hu_abs : ∑ k : ι, |u k| ≤ 2 := by
    have h1 : ∑ k : ι, |e k| = ∑ k : ι, e k :=
      Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg ((isProbVec_single i).nonneg k)
    have h2 : ∑ k : ι, |absProbVec hP t k| = ∑ k : ι, absProbVec hP t k :=
      Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg ((isProbVec_absProbVec hP t).nonneg k)
    have htri : ∑ k : ι, |u k| ≤ ∑ k : ι, (|e k| + |absProbVec hP t k|) :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa only [u, Pi.sub_apply] using abs_sub (e k) (absProbVec hP t k)
    rw [Finset.sum_add_distrib, h1, h2, (isProbVec_single i).sum_eq_one,
      (isProbVec_absProbVec hP t).sum_eq_one] at htri
    linarith
  have huv : ∀ j : ι, (u ᵥ* backwardProd P t t₀) j =
      backwardProd P t t₀ i j - absProbVec hP t₀ j := fun j ↦ by
    have hback := congrFun (absProbVec_vecMul_backwardProd hP ht) j
    simp only [u, e, sub_vecMul, Pi.sub_apply, hback]
    simp [vecMul, dotProduct, Pi.single_apply]
  calc ∑ j : ι, |backwardProd P t t₀ i j - absProbVec hP t₀ j|
      = ∑ j : ι, |(u ᵥ* backwardProd P t t₀) j| :=
        Finset.sum_congr rfl fun j _ ↦ congrArg abs (huv j).symm
    _ ≤ dobrushinCoeff (backwardProd P t t₀) * ∑ k : ι, |u k| :=
        sum_abs_vecMul_le_dobrushinCoeff_mul
          (backwardProd_mem_rowStochastic hP.mem_rowStochastic t t₀) hu_sum
    _ ≤ dobrushinCoeff (backwardProd P t t₀) * 2 :=
        mul_le_mul_of_nonneg_left hu_abs
          (dobrushinCoeff_nonneg (backwardProd_mem_rowStochastic hP.mem_rowStochastic t t₀))
    _ = 2 * dobrushinCoeff (backwardProd P t t₀) := mul_comm _ _

/-- Entrywise error bound `|backwardProd P t t₀ i j - absProbVec hP t₀ j| ≤
2 * dobrushinCoeff (backwardProd P t t₀)` for `t₀ ≤ t`. -/
theorem abs_backwardProd_sub_absProbVec_le {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) {t₀ t : ℕ} (ht : t₀ ≤ t) (i j : ι) :
    |backwardProd P t t₀ i j - absProbVec hP t₀ j| ≤
      2 * dobrushinCoeff (backwardProd P t t₀) :=
  (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
    (sum_abs_backwardProd_sub_absProbVec_le hP ht i)

/-- **Uniform exponential convergence to `absProbVec`**: under `IsUniformlyPosRowStochSeq P`, there
exist `C > 0` and `lam ∈ Set.Ioo (0 : ℝ) 1` such that for all `t₀ ≤ t` and `i, j`,
`|backwardProd P t t₀ i j - absProbVec hP t₀ j| ≤ 2 * C * lam ^ (t - t₀)`. -/
theorem IsUniformlyPosRowStochSeq.exists_exp_bound_absProbVec {P : ℕ → Matrix ι ι ℝ}
    (hP : IsUniformlyPosRowStochSeq P) :
    ∃ C > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ t₀ t, t₀ ≤ t → ∀ i j : ι,
      |backwardProd P t t₀ i j - absProbVec hP t₀ j| ≤ 2 * C * lam ^ (t - t₀) := by
  obtain ⟨C, hC, lam, hlam, hbound⟩ := hP.tendsto_dobrushinCoeff_le_exp
  exact ⟨C, hC, lam, hlam, fun t₀ t ht i j ↦ (abs_backwardProd_sub_absProbVec_le hP ht i j).trans
    ((mul_le_mul_of_nonneg_left (hbound t₀ t ht) (by norm_num)).trans_eq (mul_assoc _ _ _).symm)⟩

end BlockContraction

section ConstantPrimitive

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Any constant sequence `fun _ ↦ P` of a primitive row-stochastic matrix `P` satisfies
`IsUniformlyPosRowStochSeq`. -/
theorem isUniformlyPosRowStochSeq_const_of_isPrimitive {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hprim : P.IsPrimitive) :
    IsUniformlyPosRowStochSeq (fun _ : ℕ ↦ P) := by
  refine ⟨fun _ ↦ hP, ?_, ?_⟩
  · let S : Finset (ι × ι) := Finset.univ.filter (fun ij : ι × ι ↦ 0 < P ij.1 ij.2)
    have hS : S.Nonempty := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hpos : 0 < ∑ j : ι, P i₀ j := by rw [sum_row_of_mem_rowStochastic hP i₀]; exact one_pos
      obtain ⟨j₀, _, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
        nonneg_of_mem_rowStochastic hP).mp hpos
      exact ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    exact ⟨S.inf' hS (fun ij ↦ P ij.1 ij.2),
      (Finset.lt_inf'_iff hS).mpr fun ij hij ↦ (Finset.mem_filter.mp hij).2,
      fun _ i j hij ↦ Finset.inf'_le (fun ij : ι × ι ↦ P ij.1 ij.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)⟩
  · obtain ⟨T, hT, hpos⟩ := hprim.exists_pos_pow
    exact ⟨T, hT, fun t i j ↦ by
      rw [backwardProd_const P (by omega : t ≤ t + T), Nat.add_sub_cancel_left]; exact hpos i j⟩

/-- For a constant primitive row-stochastic sequence `fun _ ↦ P` with stationary probability
vector `π`, the canonical absolute probability sequence is constantly `π`. -/
theorem absProbVec_const_of_isPrimitive {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hprim : P.IsPrimitive) {π : ι → ℝ} (hπ : IsProbVec π)
    (hπP : π ᵥ* P = π) (t : ℕ) :
    absProbVec (isUniformlyPosRowStochSeq_const_of_isPrimitive hP hprim) t = π :=
  congrFun (absProbVec_eq (isUniformlyPosRowStochSeq_const_of_isPrimitive hP hprim)
    ⟨fun _ ↦ hπ, fun _ ↦ hπP⟩) t

/-- **Quantitative geometric convergence for primitive row-stochastic matrices**: for any
primitive `P ∈ rowStochastic ℝ ι` with stationary probability vector `π`, there exist `C > 0`
and `lam ∈ Set.Ioo (0 : ℝ) 1` such that `|(P ^ t) i j - π j| ≤ 2 * C * lam ^ t` for all
`t : ℕ` and `i, j : ι`. -/
theorem exists_exp_bound_pow_sub_of_isPrimitive {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hprim : P.IsPrimitive) {π : ι → ℝ} (hπ : IsProbVec π)
    (hπP : π ᵥ* P = π) :
    ∃ C > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (t : ℕ) (i j : ι), |(P ^ t) i j - π j| ≤ 2 * C * lam ^ t := by
  obtain ⟨C, hC, lam, hlam, hbound⟩ :=
    (isUniformlyPosRowStochSeq_const_of_isPrimitive hP hprim).exists_exp_bound_absProbVec
  refine ⟨C, hC, lam, hlam, fun t i j ↦ ?_⟩
  have h := hbound 0 t (Nat.zero_le t) i j
  rwa [backwardProd_const P (Nat.zero_le t), Nat.sub_zero,
    absProbVec_const_of_isPrimitive hP hprim hπ hπP 0] at h

end ConstantPrimitive

end UniformlyPosRowStoch

/-! ### 6. Concrete `[Nontrivial]` witnesses on `Fin 2` -/

section Witnesses

private lemma finTwo_mem_rowStochastic {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hnn : ∀ i j : Fin 2, 0 ≤ M i j) (hsum : ∀ i : Fin 2, ∑ j : Fin 2, M i j = 1) :
    M ∈ rowStochastic ℝ (Fin 2) :=
  mem_rowStochastic_iff_sum.mpr ⟨hnn, hsum⟩

/-- Non-constant 2-periodic row-stochastic sequence on `Fin 2`, alternating between
`[[1/2, 1/2], [1, 0]]` at even times and `[[3/4, 1/4], [1/4, 3/4]]` at odd times. -/
noncomputable def finTwoPeriodicSeq (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if t % 2 = 0 then Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1, 0]]
  else Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]

/-- Positive witness on `Fin 2`: `finTwoPeriodicSeq` is non-constant and 2-periodic, satisfies
`IsUniformlyPosRowStochSeq` (and hence `HasUniformPosBlockProd`) with sharp block length `T = 2`
and `p₀ = 1 / 4`, admits the exact non-constant alternating absolute probability sequence
`t ↦ if t % 2 = 0 then ![7 / 10, 3 / 10] else ![3 / 5, 2 / 5]`, satisfies `(1 / 4) ^ 2 ≤ π(t)_i`,
and is ergodic. -/
theorem finTwoPeriodicSeq_properties :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    let π : ℕ → Fin 2 → ℝ := fun t ↦
      if t % 2 = 0 then ![(7 / 10 : ℝ), 3 / 10] else ![(3 / 5 : ℝ), 2 / 5]
    finTwoPeriodicSeq 0 = A ∧ finTwoPeriodicSeq 1 = B ∧
      finTwoPeriodicSeq 0 ≠ finTwoPeriodicSeq 1 ∧
      (∀ t, finTwoPeriodicSeq (t + 2) = finTwoPeriodicSeq t) ∧
      IsUniformlyPosRowStochSeq finTwoPeriodicSeq ∧
      HasUniformPosBlockProd finTwoPeriodicSeq ∧
      (¬ ∀ t i j, 0 < backwardProd finTwoPeriodicSeq (t + 1) t i j) ∧
      ∃ hP : IsUniformlyPosRowStochSeq finTwoPeriodicSeq,
        absProbVec hP = π ∧ absProbVec hP 0 ≠ absProbVec hP 1 ∧
          (∀ t i, (1 / 4 : ℝ) ^ 2 ≤ absProbVec hP t i) ∧
          IsErgodicSeqWith finTwoPeriodicSeq (absProbVec hP) ∧
          IsErgodicChain finTwoPeriodicSeq := by
  intro A B π
  have h01 : finTwoPeriodicSeq 0 ≠ finTwoPeriodicSeq 1 := fun h ↦ by
    have he := congrFun (congrFun h 1) 1
    norm_num [finTwoPeriodicSeq] at he
  have hper : ∀ t, finTwoPeriodicSeq (t + 2) = finTwoPeriodicSeq t := fun t ↦ by
    simp only [finTwoPeriodicSeq, show (t + 2) % 2 = t % 2 by omega]
  have hA_sto : A ∈ rowStochastic ℝ (Fin 2) := finTwo_mem_rowStochastic
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A])
    (fun i ↦ by fin_cases i <;> norm_num [A, Fin.sum_univ_two])
  have hB_sto : B ∈ rowStochastic ℝ (Fin 2) := finTwo_mem_rowStochastic
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B])
    (fun i ↦ by fin_cases i <;> norm_num [B, Fin.sum_univ_two])
  have hsto : ∀ t, finTwoPeriodicSeq t ∈ rowStochastic ℝ (Fin 2) := fun t ↦ by
    by_cases ht : t % 2 = 0
    · simp only [finTwoPeriodicSeq, ht, ↓reduceIte]; exact hA_sto
    · simp only [finTwoPeriodicSeq, ht, ↓reduceIte]; exact hB_sto
  have hlow : ∀ t i j, 0 < finTwoPeriodicSeq t i j → (1 / 4 : ℝ) ≤ finTwoPeriodicSeq t i j := by
    intro t i j hij
    by_cases ht : t % 2 = 0
    · simp only [finTwoPeriodicSeq, ht, ↓reduceIte] at hij ⊢
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num
    · simp only [finTwoPeriodicSeq, ht, ↓reduceIte] at hij ⊢
      fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num
  have hblock : ∀ t i j, 0 < backwardProd finTwoPeriodicSeq (t + 2) t i j := by
    intro t i j
    rw [show t + 2 = (t + 1) + 1 by omega, backwardProd_succ_left (by omega),
      backwardProd_add_one]
    by_cases ht : t % 2 = 0
    · have ht1 : (t + 1) % 2 ≠ 0 := by omega
      simp only [finTwoPeriodicSeq, ht, ht1, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num
    · have ht1 : (t + 1) % 2 = 0 := by omega
      simp only [finTwoPeriodicSeq, ht, ht1, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num
  have hU : IsUniformlyPosRowStochSeq finTwoPeriodicSeq :=
    ⟨hsto, ⟨1 / 4, by norm_num, hlow⟩, ⟨2, by norm_num, hblock⟩⟩
  have hnot1 : ¬ ∀ t i j, 0 < backwardProd finTwoPeriodicSeq (t + 1) t i j := fun h ↦ by
    have h011 := h 0 1 1
    rw [backwardProd_add_one] at h011
    norm_num [finTwoPeriodicSeq] at h011
  have hπ_prob : ∀ t, IsProbVec (π t) := fun t ↦ by
    by_cases ht : t % 2 = 0
    · refine ⟨fun i ↦ by fin_cases i <;> norm_num [π, ht], ?_⟩
      simp [π, ht, Fin.sum_univ_two]; norm_num
    · refine ⟨fun i ↦ by fin_cases i <;> norm_num [π, ht], ?_⟩
      simp [π, ht, Fin.sum_univ_two]; norm_num
  have hπ_step : ∀ t, π (t + 1) ᵥ* finTwoPeriodicSeq t = π t := fun t ↦ by
    ext j
    by_cases ht : t % 2 = 0
    · have ht1 : (t + 1) % 2 ≠ 0 := by omega
      fin_cases j <;>
        simp [π, finTwoPeriodicSeq, ht, ht1, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
    · have ht1 : (t + 1) % 2 = 0 := by omega
      fin_cases j <;>
        simp [π, finTwoPeriodicSeq, ht, ht1, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have habs_eq : absProbVec hU = π := absProbVec_eq hU ⟨hπ_prob, hπ_step⟩
  have habs_ne : absProbVec hU 0 ≠ absProbVec hU 1 := fun h ↦ by
    have h0 := congrFun h 0; rw [habs_eq] at h0; norm_num [π] at h0
  exact ⟨by simp [finTwoPeriodicSeq, A], by simp [finTwoPeriodicSeq, B], h01, hper, hU,
    hU.hasUniformPosBlockProd, hnot1, hU, habs_eq, habs_ne,
    fun t i ↦ pow_le_absProbVec hU (by norm_num) hlow hblock t i,
    isErgodicSeqWith_absProbVec hU, (isErgodicSeqWith_absProbVec hU).isErgodicChain⟩

/-- Negative / sharpness witness on `Fin 2`: the constant identity sequence `fun _ ↦ 1` is
row-stochastic, yet fails ergodicity and `IsUniformlyPosRowStochSeq`, and every constant
probability vector `fun _ ↦ v` is an absolute probability sequence for it (so uniqueness fails).
-/
theorem finTwoIdSeq_sharpness_witness :
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    (∀ t, P t ∈ rowStochastic ℝ (Fin 2)) ∧
      (∀ t₀ t, dobrushinCoeff (backwardProd P t t₀) = 1) ∧
      ¬ IsErgodicChain P ∧ ¬ IsUniformlyPosRowStochSeq P ∧
      (∀ v : Fin 2 → ℝ, IsProbVec v → IsAbsProbSeq P (fun _ ↦ v)) ∧
      ∃ π₁ π₂ : ℕ → Fin 2 → ℝ, IsAbsProbSeq P π₁ ∧ IsAbsProbSeq P π₂ ∧ π₁ ≠ π₂ := by
  intro P
  have hsto : ∀ t, P t ∈ rowStochastic ℝ (Fin 2) := fun _ ↦ Submonoid.one_mem _
  have hdob1 : dobrushinCoeff (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [dobrushinCoeff_eq_half_sup'_sum_abs (Submonoid.one_mem _)]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun xy : Fin 2 × Fin 2 ↦ ∑ j : Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℝ) xy.1 j -
          (1 : Matrix (Fin 2) (Fin 2) ℝ) xy.2 j|) = 2 :=
      le_antisymm
        (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
          fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.one_apply] <;> norm_num)
        (le_trans (by simp [Fin.sum_univ_two]; norm_num)
          (Finset.le_sup' (f := fun xy : Fin 2 × Fin 2 ↦
              ∑ j : Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℝ) xy.1 j -
                (1 : Matrix (Fin 2) (Fin 2) ℝ) xy.2 j|)
            (Finset.mem_univ (0, 1))))
    rw [hsup]; norm_num
  have hdob : ∀ t₀ t, dobrushinCoeff (backwardProd P t t₀) = 1 := fun t₀ t ↦ by
    rcases le_total t₀ t with h | h
    · rw [backwardProd_const (1 : Matrix (Fin 2) (Fin 2) ℝ) h, one_pow, hdob1]
    · rw [backwardProd_of_le h, hdob1]
  have hnot_erg : ¬ IsErgodicChain P := by
    rw [isErgodicChain_iff_tendsto_dobrushinCoeff hsto]
    intro h; have h0 := h 0; simp_rw [hdob 0] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  have hnot_unif : ¬ IsUniformlyPosRowStochSeq P := fun hU ↦ by
    obtain ⟨T, _, hblock⟩ := hU.exists_pos_block
    have h01 := hblock 0 0 1
    rw [backwardProd_const (1 : Matrix (Fin 2) (Fin 2) ℝ) (Nat.zero_le _), one_pow] at h01
    simp at h01
  have habs_all : ∀ v : Fin 2 → ℝ, IsProbVec v → IsAbsProbSeq P (fun _ ↦ v) :=
    fun v hv ↦ ⟨fun _ ↦ hv, fun _ ↦ by simp [P]⟩
  refine ⟨hsto, hdob, hnot_erg, hnot_unif, habs_all,
    fun _ ↦ Pi.single 0 (1 : ℝ), fun _ ↦ Pi.single 1 (1 : ℝ),
    habs_all _ (isProbVec_single 0), habs_all _ (isProbVec_single 1), fun h ↦ ?_⟩
  have h0 := congrFun (congrFun h 0) 0; simp at h0

end Witnesses

end Matrix
