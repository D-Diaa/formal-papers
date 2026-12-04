module

public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Schmidt Decomposition Numbers, Entanglement Entropy, and Approximate Ground-State Projections

For bipartite states `Ψ ∈ HilbertTensor ℂ H₁ H₂` on completed complex Hilbert tensor products
and bounded bipartite operators `O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂`, this module
defines:

- `HilbertTensor.schmidtCoeff`: the Schmidt coefficients `λⱼ(Ψ) = aⱼ(bipartiteToHS Ψ)` defined via
  the approximation numbers of the Hilbert–Schmidt bipartite representation.
- `HilbertTensor.schmidtRank`: the Schmidt rank of a bipartite state `Ψ` in `ℕ∞`, defined as the
  infimum number of pure-tensor summands representing `Ψ`.
- `HilbertTensor.opSchmidtRank`: the operator Schmidt rank of `O` in `ℕ∞`, defined as the infimum
  number of product-operator summands `mapL (A i) (B i)` representing `O`.
- `HilbertTensor.entanglementEntropy`: the von Neumann entanglement entropy in `ℝ≥0∞`,
  `S(Ψ) = ∑' j, ENNReal.ofReal (Real.negMulLog (schmidtCoeff Ψ j ^ 2))`.
- `HilbertTensor.IsAGSP`: approximate ground-state projections `(δ, ε, D)`-AGSP relative to a
  target unit state `Ω` and approximate ground state `Ω_K`.

## Main results

- Monotonicity, operator-norm identity, norm bound, finiteness characterization, and product-state
  formulas for `schmidtCoeff` and `entanglementEntropy`.
- Subadditive and submultiplicative calculus for `schmidtRank` and `opSchmidtRank`, including
  `opSchmidtRank_comp_le`, `opSchmidtRank_pow_le`, and `schmidtRank_apply_le`.
- Contraction on the orthogonal complement of `Ω_K`
  (`HilbertTensor.IsAGSP.norm_apply_orthogonal_le`) and parameter monotonicity
  (`HilbertTensor.IsAGSP.mono`).
- Concrete zero-axiom positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` for product
  states, maximally entangled Bell states, rank-one AGSPs, and the zero operator.
-/

public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct

namespace HilbertTensor

section CompleteDefinitions

universe u v

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The `j`-th Schmidt coefficient of a bipartite state `Ψ : HilbertTensor ℂ H₁ H₂`, defined as
the `j`-th approximation number (singular value) of `ContinuousLinearMap.bipartiteToHS Ψ`. -/
noncomputable def schmidtCoeff (Ψ : HilbertTensor ℂ H₁ H₂) (j : ℕ) : ℝ :=
  ((ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Ψ).singularValue j : ℝ)

/-- Unapplied definitional equation for `HilbertTensor.schmidtCoeff`. -/
theorem schmidtCoeff_def (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtCoeff Ψ = fun j ↦
      ((ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Ψ).singularValue j : ℝ) :=
  (rfl)

/-- Pointwise evaluation of `HilbertTensor.schmidtCoeff`. -/
@[simp]
theorem schmidtCoeff_apply (Ψ : HilbertTensor ℂ H₁ H₂) (j : ℕ) :
    schmidtCoeff Ψ j = ((ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Ψ).singularValue j : ℝ) :=
  (rfl)

/-- The bipartite von Neumann entanglement entropy in `ℝ≥0∞`,
`S(Ψ) = ∑' j : ℕ, ENNReal.ofReal (Real.negMulLog (schmidtCoeff Ψ j ^ 2))`. -/
noncomputable def entanglementEntropy (Ψ : HilbertTensor ℂ H₁ H₂) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (Real.negMulLog (schmidtCoeff Ψ j ^ 2))

/-- Definitional equation for `HilbertTensor.entanglementEntropy`. -/
theorem entanglementEntropy_def (Ψ : HilbertTensor ℂ H₁ H₂) :
    entanglementEntropy Ψ =
      ∑' j : ℕ, ENNReal.ofReal (Real.negMulLog (schmidtCoeff Ψ j ^ 2)) :=
  (rfl)

end CompleteDefinitions

section RankAndAGSPDefinitions

universe u v

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The Schmidt rank of a bipartite state `Ψ : HilbertTensor ℂ H₁ H₂` in `ℕ∞`, defined as the
minimum number of pure-tensor summands `tmul ℂ (u i) (v i)` summing to `Ψ`. -/
noncomputable def schmidtRank (Ψ : HilbertTensor ℂ H₁ H₂) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ (m : ℕ) (u : Fin m → H₁) (v : Fin m → H₂),
    (m : ℕ∞) = r ∧ Ψ = ∑ i : Fin m, tmul ℂ (u i) (v i)}

/-- Definitional equation for `HilbertTensor.schmidtRank`. -/
theorem schmidtRank_def (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank Ψ = sInf {r : ℕ∞ | ∃ (m : ℕ) (u : Fin m → H₁) (v : Fin m → H₂),
      (m : ℕ∞) = r ∧ Ψ = ∑ i : Fin m, tmul ℂ (u i) (v i)} :=
  (rfl)

/-- The operator Schmidt rank of a bounded operator
`O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂` in `ℕ∞`, defined as the minimum number of
product-operator summands `mapL (A i) (B i)` summing to `O`. -/
noncomputable def opSchmidtRank (O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ (m : ℕ) (A : Fin m → (H₁ →L[ℂ] H₁)) (B : Fin m → (H₂ →L[ℂ] H₂)),
    (m : ℕ∞) = r ∧ O = ∑ i : Fin m, mapL (A i) (B i)}

/-- Definitional equation for `HilbertTensor.opSchmidtRank`. -/
theorem opSchmidtRank_def (O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    opSchmidtRank O = sInf {r : ℕ∞ | ∃ (m : ℕ) (A : Fin m → (H₁ →L[ℂ] H₁))
      (B : Fin m → (H₂ →L[ℂ] H₂)), (m : ℕ∞) = r ∧ O = ∑ i : Fin m, mapL (A i) (B i)} :=
  (rfl)

/-- Approximate ground-state projection predicate: `K` is a `(δ, ε, D)`-AGSP relative to the
target unit state `Ω` and approximate unit ground state `Ω_K`. -/
def IsAGSP (K : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (Ω Ω_K : HilbertTensor ℂ H₁ H₂) (δ ε : ℝ) (D : ℕ) : Prop :=
  IsSelfAdjoint K ∧ ‖Ω‖ = 1 ∧ ‖Ω_K‖ = 1 ∧ K Ω_K = Ω_K ∧ ‖Ω - Ω_K‖ ≤ δ ∧
    ‖K ∘L (ContinuousLinearMap.id ℂ _ - InnerProductSpace.rankOne ℂ Ω_K Ω_K)‖ ≤ ε ∧
    opSchmidtRank K ≤ D

/-- Unfolding characterization of `HilbertTensor.IsAGSP`. -/
@[simp]
theorem isAGSP_iff (K : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (Ω Ω_K : HilbertTensor ℂ H₁ H₂) (δ ε : ℝ) (D : ℕ) :
    IsAGSP K Ω Ω_K δ ε D ↔
      IsSelfAdjoint K ∧ ‖Ω‖ = 1 ∧ ‖Ω_K‖ = 1 ∧ K Ω_K = Ω_K ∧ ‖Ω - Ω_K‖ ≤ δ ∧
        ‖K ∘L (ContinuousLinearMap.id ℂ _ - InnerProductSpace.rankOne ℂ Ω_K Ω_K)‖ ≤ ε ∧
        opSchmidtRank K ≤ D :=
  Iff.rfl

end RankAndAGSPDefinitions

section SchmidtCoefficients

universe u v

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Every Schmidt coefficient is nonnegative. -/
theorem schmidtCoeff_nonneg (Ψ : HilbertTensor ℂ H₁ H₂) (j : ℕ) :
    0 ≤ schmidtCoeff Ψ j :=
  NNReal.coe_nonneg _

/-- The sequence of Schmidt coefficients `j ↦ schmidtCoeff Ψ j` is antitone. -/
theorem antitone_schmidtCoeff (Ψ : HilbertTensor ℂ H₁ H₂) :
    Antitone (schmidtCoeff Ψ) :=
  fun _ _ h ↦ NNReal.coe_le_coe.mpr
    ((ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Ψ).antitone_singularValue h)

/-- The zeroth Schmidt coefficient equals the operator norm of `bipartiteToHS Ψ`. -/
theorem schmidtCoeff_zero_eq_opNorm (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtCoeff Ψ 0 = ‖ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Ψ‖ := by
  rw [schmidtCoeff_apply, ContinuousLinearMap.singularValue_zero, coe_nnNorm]

/-- Every Schmidt coefficient is bounded above by the norm of the state `‖Ψ‖`. -/
theorem schmidtCoeff_le_norm (Ψ : HilbertTensor ℂ H₁ H₂) (j : ℕ) :
    schmidtCoeff Ψ j ≤ ‖Ψ‖ := by
  refine (antitone_schmidtCoeff Ψ (Nat.zero_le j)).trans ?_
  rw [schmidtCoeff_zero_eq_opNorm]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (ContinuousLinearMap.HilbertDual ℂ H₂)
  have hhs := ContinuousLinearMap.isHilbertSchmidt_bipartiteToHS (𝕜 := ℂ) Ψ
  exact (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
    (hhs.hilbertSchmidtEnergy_ne_top b)).trans_eq
    (ContinuousLinearMap.hilbertSchmidtNorm_bipartiteToHS (𝕜 := ℂ) Ψ)

/-- All Schmidt coefficients of the zero state vanish. -/
theorem schmidtCoeff_zero_vec (j : ℕ) :
    schmidtCoeff (0 : HilbertTensor ℂ H₁ H₂) j = 0 := by
  simp

private theorem norm_evalCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) :
    ‖ContinuousLinearMap.HilbertDual.evalCLM (𝕜 := ℂ) v‖ = ‖v‖ := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds (norm_nonneg v) (fun f ↦ ?_) fun N hN hle ↦ ?_
  · rw [ContinuousLinearMap.HilbertDual.evalCLM_apply]
    exact (f.toStrongDual.le_opNorm v).trans_eq
      (by rw [ContinuousLinearMap.HilbertDual.norm_eq, mul_comm])
  · have h1 := hle (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ H v)
    rw [ContinuousLinearMap.HilbertDual.evalCLM_apply,
      ContinuousLinearMap.HilbertDual.toDualEquiv_apply_eval,
      (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ H).norm_map] at h1
    have hnorm_sq : ‖⟪v, v⟫_ℂ‖ = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, norm_algebraMap',
        Real.norm_of_nonneg (norm_nonneg v)]
    rw [hnorm_sq] at h1
    rcases eq_or_ne ‖v‖ 0 with hv | hv
    · rw [hv]; exact hN
    · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg v) hv.symm)).mp
        (by simpa [sq] using h1)

/-- The zeroth Schmidt coefficient of a pure tensor `tmul ℂ u v` equals `‖u‖ * ‖v‖`. -/
theorem schmidtCoeff_tmul_zero (u : H₁) (v : H₂) :
    schmidtCoeff (tmul ℂ u v) 0 = ‖u‖ * ‖v‖ := by
  rw [schmidtCoeff_zero_eq_opNorm, tmul_def, ContinuousLinearMap.bipartiteToHS_coe_tmul,
    ContinuousLinearMap.norm_smulRight_apply, norm_evalCLM, mul_comm]

/-- All higher Schmidt coefficients (`j + 1`) of a pure tensor `tmul ℂ u v` vanish. -/
theorem schmidtCoeff_tmul_succ (u : H₁) (v : H₂) (j : ℕ) :
    schmidtCoeff (tmul ℂ u v) (j + 1) = 0 := by
  rw [schmidtCoeff_apply, tmul_def, ContinuousLinearMap.bipartiteToHS_coe_tmul]
  set T : ContinuousLinearMap.HilbertDual ℂ H₂ →L[ℂ] H₁ :=
    (ContinuousLinearMap.HilbertDual.evalCLM (𝕜 := ℂ) v).smulRight u
  have hrank : T.rank ≤ ((j + 1 : ℕ) : Cardinal) := by
    have hrange : LinearMap.range (T : ContinuousLinearMap.HilbertDual ℂ H₂ →ₗ[ℂ] H₁) ≤
        Submodule.span ℂ {u} := by
      rintro _ ⟨f, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    have hspan : Module.rank ℂ (Submodule.span ℂ ({u} : Set H₁)) ≤ 1 := by
      simpa using rank_span_le ({u} : Set H₁)
    exact (Submodule.rank_mono hrange).trans
      (hspan.trans (Nat.one_le_cast.mpr (Nat.succ_pos j)))
  rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le hrank, NNReal.coe_zero]

/-- The entanglement entropy of a unit product state `tmul ℂ u v` is zero. -/
theorem entanglementEntropy_tmul_of_norm_eq_one {u : H₁} {v : H₂}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    entanglementEntropy (tmul ℂ u v) = 0 := by
  rw [entanglementEntropy_def]
  have hterm : ∀ j : ℕ, Real.negMulLog (schmidtCoeff (tmul ℂ u v) j ^ 2) = 0 := by
    intro j
    cases j with
    | zero =>
      rw [schmidtCoeff_tmul_zero, hu, hv]
      simp
    | succ k =>
      rw [schmidtCoeff_tmul_succ]
      simp
  simp_rw [hterm]
  simp

/-- The entanglement entropy of the zero state is zero. -/
theorem entanglementEntropy_zero :
    entanglementEntropy (0 : HilbertTensor ℂ H₁ H₂) = 0 := by
  simp [entanglementEntropy_def]

private theorem negMulLog_schmidtCoeff_sq_nonneg {Ψ : HilbertTensor ℂ H₁ H₂}
    (hΨ : ‖Ψ‖ ≤ 1) (j : ℕ) :
    0 ≤ Real.negMulLog (schmidtCoeff Ψ j ^ 2) := by
  refine Real.negMulLog_nonneg (sq_nonneg _) ?_
  exact pow_le_one₀ (schmidtCoeff_nonneg Ψ j) ((schmidtCoeff_le_norm Ψ j).trans hΨ)

/-- For a state `Ψ` with `‖Ψ‖ ≤ 1` and summable entropy terms, `entanglementEntropy Ψ` equals
`ENNReal.ofReal` of the real series `∑' j : ℕ, Real.negMulLog (schmidtCoeff Ψ j ^ 2)`. -/
theorem entanglementEntropy_eq_ofReal_tsum {Ψ : HilbertTensor ℂ H₁ H₂} (hΨ : ‖Ψ‖ ≤ 1)
    (hs : Summable (fun j : ℕ ↦ Real.negMulLog (schmidtCoeff Ψ j ^ 2))) :
    entanglementEntropy Ψ =
      ENNReal.ofReal (∑' j : ℕ, Real.negMulLog (schmidtCoeff Ψ j ^ 2)) := by
  rw [entanglementEntropy_def,
    ENNReal.ofReal_tsum_of_nonneg (negMulLog_schmidtCoeff_sq_nonneg hΨ) hs]

/-- For a state `Ψ` with `‖Ψ‖ ≤ 1`, `entanglementEntropy Ψ` is finite if and only if the real
entropy series `j ↦ Real.negMulLog (schmidtCoeff Ψ j ^ 2)` is summable. -/
theorem entanglementEntropy_ne_top_iff {Ψ : HilbertTensor ℂ H₁ H₂} (hΨ : ‖Ψ‖ ≤ 1) :
    entanglementEntropy Ψ ≠ ⊤ ↔
      Summable (fun j : ℕ ↦ Real.negMulLog (schmidtCoeff Ψ j ^ 2)) := by
  constructor
  · intro hne
    rw [entanglementEntropy_def] at hne
    refine (ENNReal.summable_toReal hne).congr fun j ↦ ?_
    exact ENNReal.toReal_ofReal (negMulLog_schmidtCoeff_sq_nonneg hΨ j)
  · intro hs
    rw [entanglementEntropy_eq_ofReal_tsum hΨ hs]
    exact ENNReal.ofReal_ne_top

/-- For a state `Ψ` with `‖Ψ‖ ≤ 1`, if the real entropy series diverges, then
`entanglementEntropy Ψ = ⊤`. -/
theorem entanglementEntropy_eq_top_of_not_summable {Ψ : HilbertTensor ℂ H₁ H₂} (hΨ : ‖Ψ‖ ≤ 1)
    (hns : ¬ Summable (fun j : ℕ ↦ Real.negMulLog (schmidtCoeff Ψ j ^ 2))) :
    entanglementEntropy Ψ = ⊤ :=
  not_ne_iff.mp fun hne ↦ hns ((entanglementEntropy_ne_top_iff hΨ).mp hne)

end SchmidtCoefficients

section SchmidtRankCalculus

universe u v

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private theorem exists_nat_eq_of_lt_top {x : ℕ∞} (hx : x < ⊤) : ∃ m : ℕ, (m : ℕ∞) = x :=
  ENat.ne_top_iff_exists.mp hx.ne

private theorem mem_of_sInf_lt_top {S : Set ℕ∞} (hS : sInf S < ⊤) : sInf S ∈ S := by
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hS
    exact lt_irrefl _ hS
  exact csInf_mem hne

/-- Characterization of `schmidtRank Ψ ≤ n` for `n : ℕ`. -/
theorem schmidtRank_le_iff {Ψ : HilbertTensor ℂ H₁ H₂} {n : ℕ} :
    schmidtRank Ψ ≤ n ↔
      ∃ (m : ℕ) (u : Fin m → H₁) (v : Fin m → H₂),
        m ≤ n ∧ Ψ = ∑ i : Fin m, tmul ℂ (u i) (v i) := by
  rw [schmidtRank_def]
  constructor
  · intro hle
    have hlt : sInf {r : ℕ∞ | ∃ (m : ℕ) (u : Fin m → H₁) (v : Fin m → H₂),
        (m : ℕ∞) = r ∧ Ψ = ∑ i : Fin m, tmul ℂ (u i) (v i)} < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top n)
    obtain ⟨m, u, v, hm, hΨ⟩ := mem_of_sInf_lt_top hlt
    exact ⟨m, u, v, Nat.cast_le.mp (hm.trans_le hle), hΨ⟩
  · rintro ⟨m, u, v, hmn, hΨ⟩
    refine (sInf_le ?_).trans (Nat.cast_le.mpr hmn)
    exact ⟨m, u, v, rfl, hΨ⟩

/-- Characterization of `opSchmidtRank O ≤ n` for `n : ℕ`. -/
theorem opSchmidtRank_le_iff {O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂} {n : ℕ} :
    opSchmidtRank O ≤ n ↔
      ∃ (m : ℕ) (A : Fin m → (H₁ →L[ℂ] H₁)) (B : Fin m → (H₂ →L[ℂ] H₂)),
        m ≤ n ∧ O = ∑ i : Fin m, mapL (A i) (B i) := by
  rw [opSchmidtRank_def]
  constructor
  · intro hle
    have hlt : sInf {r : ℕ∞ | ∃ (m : ℕ) (A : Fin m → (H₁ →L[ℂ] H₁)) (B : Fin m → (H₂ →L[ℂ] H₂)),
        (m : ℕ∞) = r ∧ O = ∑ i : Fin m, mapL (A i) (B i)} < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top n)
    obtain ⟨m, A, B, hm, hO⟩ := mem_of_sInf_lt_top hlt
    exact ⟨m, A, B, Nat.cast_le.mp (hm.trans_le hle), hO⟩
  · rintro ⟨m, A, B, hmn, hO⟩
    refine (sInf_le ?_).trans (Nat.cast_le.mpr hmn)
    exact ⟨m, A, B, rfl, hO⟩

/-- A state has Schmidt rank `0` if and only if it is `0`. -/
theorem schmidtRank_eq_zero_iff {Ψ : HilbertTensor ℂ H₁ H₂} :
    schmidtRank Ψ = 0 ↔ Ψ = 0 := by
  constructor
  · intro h0
    obtain ⟨m, u, v, hm, hΨ⟩ := schmidtRank_le_iff.mp (le_of_eq h0)
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simpa using hΨ
  · rintro rfl
    exact le_antisymm
      (schmidtRank_le_iff.mpr ⟨0, Fin.elim0, Fin.elim0, le_rfl, by simp⟩) bot_le

/-- An operator has operator Schmidt rank `0` if and only if it is `0`. -/
theorem opSchmidtRank_eq_zero_iff {O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂} :
    opSchmidtRank O = 0 ↔ O = 0 := by
  constructor
  · intro h0
    obtain ⟨m, A, B, hm, hO⟩ := opSchmidtRank_le_iff.mp (le_of_eq h0)
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simpa using hO
  · rintro rfl
    exact le_antisymm
      (opSchmidtRank_le_iff.mpr ⟨0, Fin.elim0, Fin.elim0, le_rfl, by simp⟩) bot_le

/-- The zero state has Schmidt rank `0`. -/
@[simp]
theorem schmidtRank_zero :
    schmidtRank (0 : HilbertTensor ℂ H₁ H₂) = 0 :=
  schmidtRank_eq_zero_iff.mpr rfl

/-- Every pure tensor `tmul ℂ u v` has Schmidt rank at most `1`. -/
theorem schmidtRank_tmul_le_one (u : H₁) (v : H₂) :
    schmidtRank (tmul ℂ u v) ≤ 1 :=
  schmidtRank_le_iff.mpr ⟨1, fun _ ↦ u, fun _ ↦ v, le_rfl, by simp⟩

/-- Schmidt rank is subadditive under addition. -/
theorem schmidtRank_add_le (Ψ Φ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (Ψ + Φ) ≤ schmidtRank Ψ + schmidtRank Φ := by
  rcases eq_or_ne (schmidtRank Ψ) ⊤ with hΨ | hΨ
  · simp [hΨ]
  rcases eq_or_ne (schmidtRank Φ) ⊤ with hΦ | hΦ
  · simp [hΦ]
  obtain ⟨m, hm⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr hΨ)
  obtain ⟨n, hn⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr hΦ)
  obtain ⟨m', u₁, v₁, hm', hΨ_eq⟩ := schmidtRank_le_iff.mp hm.symm.le
  obtain ⟨n', u₂, v₂, hn', hΦ_eq⟩ := schmidtRank_le_iff.mp hn.symm.le
  have hsum : Ψ + Φ = ∑ i : Fin (m' + n'),
      tmul ℂ (Fin.append u₁ u₂ i) (Fin.append v₁ v₂ i) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← hΨ_eq, ← hΦ_eq]
  rw [← hm, ← hn, ← Nat.cast_add]
  exact schmidtRank_le_iff.mpr ⟨m' + n', Fin.append u₁ u₂, Fin.append v₁ v₂,
    Nat.add_le_add hm' hn', hsum⟩

/-- Scaling a bipartite state does not increase its Schmidt rank. -/
theorem schmidtRank_smul_le (c : ℂ) (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (c • Ψ) ≤ schmidtRank Ψ := by
  rcases eq_or_ne (schmidtRank Ψ) ⊤ with hΨ | hΨ
  · simp [hΨ]
  obtain ⟨m, hm⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr hΨ)
  obtain ⟨m', u, v, hm', hΨ_eq⟩ := schmidtRank_le_iff.mp hm.symm.le
  have hsmul : c • Ψ = ∑ i : Fin m', tmul ℂ (c • u i) (v i) := by
    rw [hΨ_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_tmul']
  rw [← hm]
  exact schmidtRank_le_iff.mpr ⟨m', fun i ↦ c • u i, v, hm', hsmul⟩

/-- Schmidt rank is subadditive over finite sums. -/
theorem schmidtRank_sum_le {ι : Type*} (s : Finset ι) (f : ι → HilbertTensor ℂ H₁ H₂) :
    schmidtRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, schmidtRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schmidtRank_add_le _ _).trans (add_le_add_right ih _)

/-- The zero operator has operator Schmidt rank `0`. -/
@[simp]
theorem opSchmidtRank_zero :
    opSchmidtRank (0 : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) = 0 :=
  opSchmidtRank_eq_zero_iff.mpr rfl

/-- Every product operator `mapL A B` has operator Schmidt rank at most `1`. -/
theorem opSchmidtRank_mapL_le_one (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    opSchmidtRank (mapL A B) ≤ 1 :=
  opSchmidtRank_le_iff.mpr ⟨1, fun _ ↦ A, fun _ ↦ B, le_rfl, by simp⟩

/-- The identity operator has operator Schmidt rank at most `1`. -/
theorem opSchmidtRank_one_le :
    opSchmidtRank (1 : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) ≤ 1 := by
  have h1 : (1 : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) =
      mapL (.id ℂ H₁) (.id ℂ H₂) := by
    rw [mapL_id_id]
    rfl
  rw [h1]
  exact opSchmidtRank_mapL_le_one _ _

/-- Operator Schmidt rank is subadditive under addition. -/
theorem opSchmidtRank_add_le (O₁ O₂ : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    opSchmidtRank (O₁ + O₂) ≤ opSchmidtRank O₁ + opSchmidtRank O₂ := by
  rcases eq_or_ne (opSchmidtRank O₁) ⊤ with h₁ | h₁
  · simp [h₁]
  rcases eq_or_ne (opSchmidtRank O₂) ⊤ with h₂ | h₂
  · simp [h₂]
  obtain ⟨m, hm⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr h₁)
  obtain ⟨n, hn⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr h₂)
  obtain ⟨m', A₁, B₁, hm', hO₁⟩ := opSchmidtRank_le_iff.mp hm.symm.le
  obtain ⟨n', A₂, B₂, hn', hO₂⟩ := opSchmidtRank_le_iff.mp hn.symm.le
  have hsum : O₁ + O₂ = ∑ i : Fin (m' + n'),
      mapL (Fin.append A₁ A₂ i) (Fin.append B₁ B₂ i) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← hO₁, ← hO₂]
  rw [← hm, ← hn, ← Nat.cast_add]
  exact opSchmidtRank_le_iff.mpr ⟨m' + n', Fin.append A₁ A₂, Fin.append B₁ B₂,
    Nat.add_le_add hm' hn', hsum⟩

/-- Scaling a bounded operator does not increase its operator Schmidt rank. -/
theorem opSchmidtRank_smul_le (c : ℂ) (O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    opSchmidtRank (c • O) ≤ opSchmidtRank O := by
  rcases eq_or_ne (opSchmidtRank O) ⊤ with hO | hO
  · simp [hO]
  obtain ⟨m, hm⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr hO)
  obtain ⟨m', A, B, hm', hO_eq⟩ := opSchmidtRank_le_iff.mp hm.symm.le
  have hsmul : c • O = ∑ i : Fin m', mapL (c • A i) (B i) := by
    rw [hO_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mapL_smul_left]
  rw [← hm]
  exact opSchmidtRank_le_iff.mpr ⟨m', fun i ↦ c • A i, B, hm', hsmul⟩

/-- Operator Schmidt rank is submultiplicative under operator composition. -/
theorem opSchmidtRank_comp_le (O₁ O₂ : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    opSchmidtRank (O₁ ∘L O₂) ≤ opSchmidtRank O₁ * opSchmidtRank O₂ := by
  rcases eq_or_ne (opSchmidtRank O₁) 0 with h₁0 | h₁0
  · obtain rfl := opSchmidtRank_eq_zero_iff.mp h₁0
    simp
  rcases eq_or_ne (opSchmidtRank O₂) 0 with h₂0 | h₂0
  · obtain rfl := opSchmidtRank_eq_zero_iff.mp h₂0
    simp
  rcases eq_or_ne (opSchmidtRank O₁) ⊤ with h₁ | h₁
  · simp [h₁, h₂0]
  rcases eq_or_ne (opSchmidtRank O₂) ⊤ with h₂ | h₂
  · simp [h₁0, h₂]
  obtain ⟨m, hm⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr h₁)
  obtain ⟨n, hn⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr h₂)
  obtain ⟨m', A₁, B₁, hm', hO₁⟩ := opSchmidtRank_le_iff.mp hm.symm.le
  obtain ⟨n', A₂, B₂, hn', hO₂⟩ := opSchmidtRank_le_iff.mp hn.symm.le
  let e := finProdFinEquiv (m := m') (n := n')
  let A : Fin (m' * n') → (H₁ →L[ℂ] H₁) := fun k ↦ A₁ (e.symm k).1 ∘L A₂ (e.symm k).2
  let B : Fin (m' * n') → (H₂ →L[ℂ] H₂) := fun k ↦ B₁ (e.symm k).1 ∘L B₂ (e.symm k).2
  have hcomp : O₁ ∘L O₂ = ∑ k : Fin (m' * n'), mapL (A k) (B k) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, hO₁, hO₂, sum_apply, map_sum]
    rw [Finset.sum_comm]
    have hprod : ∑ i : Fin m', ∑ j : Fin n', mapL (A₁ i) (B₁ i) (mapL (A₂ j) (B₂ j) x) =
        ∑ p : Fin m' × Fin n', mapL (A₁ p.1 ∘L A₂ p.2) (B₁ p.1 ∘L B₂ p.2) x := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ContinuousLinearMap.comp_apply, ← mapL_comp]
    rw [hprod]
    refine Fintype.sum_equiv e
      (fun p : Fin m' × Fin n' ↦ mapL (A₁ p.1 ∘L A₂ p.2) (B₁ p.1 ∘L B₂ p.2) x)
      (fun k ↦ mapL (A k) (B k) x) fun p ↦ ?_
    simp only [A, B, Equiv.symm_apply_apply]
  rw [← hm, ← hn, ← Nat.cast_mul]
  exact opSchmidtRank_le_iff.mpr ⟨m' * n', A, B, Nat.mul_le_mul hm' hn', hcomp⟩

/-- Operator Schmidt rank of an operator power `O ^ k` is at most `(opSchmidtRank O) ^ k`. -/
theorem opSchmidtRank_pow_le (O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) (k : ℕ) :
    opSchmidtRank (O ^ k) ≤ opSchmidtRank O ^ k := by
  induction k with
  | zero => simpa using opSchmidtRank_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (opSchmidtRank_comp_le (O ^ k) O).trans (by gcongr)

/-- Applying an operator `O` to a bipartite state `Ψ` satisfies
`schmidtRank (O Ψ) ≤ opSchmidtRank O * schmidtRank Ψ`. -/
theorem schmidtRank_apply_le (O : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (Ψ : HilbertTensor ℂ H₁ H₂) :
    schmidtRank (O Ψ) ≤ opSchmidtRank O * schmidtRank Ψ := by
  rcases eq_or_ne (opSchmidtRank O) 0 with hO0 | hO0
  · obtain rfl := opSchmidtRank_eq_zero_iff.mp hO0
    simp
  rcases eq_or_ne (schmidtRank Ψ) 0 with hΨ0 | hΨ0
  · obtain rfl := schmidtRank_eq_zero_iff.mp hΨ0
    simp
  rcases eq_or_ne (opSchmidtRank O) ⊤ with hO | hO
  · simp [hO, hΨ0]
  rcases eq_or_ne (schmidtRank Ψ) ⊤ with hΨ | hΨ
  · simp [hO0, hΨ]
  obtain ⟨m, hm⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr hO)
  obtain ⟨n, hn⟩ := exists_nat_eq_of_lt_top (lt_top_iff_ne_top.mpr hΨ)
  obtain ⟨m', A, B, hm', hO_eq⟩ := opSchmidtRank_le_iff.mp hm.symm.le
  obtain ⟨n', u, v, hn', hΨ_eq⟩ := schmidtRank_le_iff.mp hn.symm.le
  let e := finProdFinEquiv (m := m') (n := n')
  let u' : Fin (m' * n') → H₁ := fun k ↦ A (e.symm k).1 (u (e.symm k).2)
  let v' : Fin (m' * n') → H₂ := fun k ↦ B (e.symm k).1 (v (e.symm k).2)
  have happly : O Ψ = ∑ k : Fin (m' * n'), tmul ℂ (u' k) (v' k) := by
    rw [hO_eq, hΨ_eq, sum_apply]
    simp_rw [map_sum, mapL_tmul]
    rw [← Fintype.sum_prod_type (f := fun p : Fin m' × Fin n' ↦
      tmul ℂ (A p.1 (u p.2)) (B p.1 (v p.2)))]
    refine Fintype.sum_equiv e
      (fun p : Fin m' × Fin n' ↦ tmul ℂ (A p.1 (u p.2)) (B p.1 (v p.2)))
      (fun k ↦ tmul ℂ (u' k) (v' k)) fun p ↦ ?_
    simp only [u', v', Equiv.symm_apply_apply]
  rw [← hm, ← hn, ← Nat.cast_mul]
  exact schmidtRank_le_iff.mpr ⟨m' * n', u', v', Nat.mul_le_mul hm' hn', happly⟩

end SchmidtRankCalculus

section AGSPProperties

universe u v

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- **Orthogonal contraction of an AGSP.** If `K` is a `(δ, ε, D)`-AGSP relative to `(Ω, Ω_K)`,
then for every vector `ψ` orthogonal to `Ω_K`, `‖K ψ‖ ≤ ε * ‖ψ‖`. -/
theorem IsAGSP.norm_apply_orthogonal_le
    {K : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    {Ω Ω_K : HilbertTensor ℂ H₁ H₂} {δ ε : ℝ} {D : ℕ}
    (hK : IsAGSP K Ω Ω_K δ ε D) {ψ : HilbertTensor ℂ H₁ H₂}
    (hψ : ⟪Ω_K, ψ⟫_ℂ = 0) :
    ‖K ψ‖ ≤ ε * ‖ψ‖ := by
  have hproj :
      (ContinuousLinearMap.id ℂ (HilbertTensor ℂ H₁ H₂) -
        InnerProductSpace.rankOne ℂ Ω_K Ω_K) ψ = ψ := by
    simp [InnerProductSpace.rankOne_apply, hψ]
  have hcomp : K ψ =
      (K ∘L (ContinuousLinearMap.id ℂ _ - InnerProductSpace.rankOne ℂ Ω_K Ω_K)) ψ := by
    rw [ContinuousLinearMap.comp_apply, hproj]
  rw [hcomp]
  exact (ContinuousLinearMap.le_opNorm _ ψ).trans
    (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.1 (norm_nonneg ψ))

/-- Monotonicity of `IsAGSP` in the error and bond-dimension parameters `δ`, `ε`, and `D`. -/
theorem IsAGSP.mono
    {K : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    {Ω Ω_K : HilbertTensor ℂ H₁ H₂} {δ δ' ε ε' : ℝ} {D D' : ℕ}
    (hK : IsAGSP K Ω Ω_K δ ε D) (hδ : δ ≤ δ') (hε : ε ≤ ε') (hD : D ≤ D') :
    IsAGSP K Ω Ω_K δ' ε' D' :=
  ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1.trans hδ,
    hK.2.2.2.2.2.1.trans hε, hK.2.2.2.2.2.2.trans (Nat.cast_le.mpr hD)⟩

/-- Rank-one projector onto a pure tensor factors as `mapL` of factor rank-one operators. -/
theorem rankOne_tmul_eq_mapL (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    InnerProductSpace.rankOne ℂ (tmul ℂ u₁ v₁) (tmul ℂ u₂ v₂) =
      mapL (InnerProductSpace.rankOne ℂ u₁ u₂) (InnerProductSpace.rankOne ℂ v₁ v₂) := by
  refine hom_ext fun x y ↦ ?_
  rw [mapL_tmul, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_tmul, smul_tmul', tmul_smul, smul_smul, mul_comm]

/-- The zero operator is never an AGSP for any parameters `(δ, ε, D)`. -/
theorem not_isAGSP_zero (Ω Ω_K : HilbertTensor ℂ H₁ H₂) (δ ε : ℝ) (D : ℕ) :
    ¬ IsAGSP (0 : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) Ω Ω_K δ ε D := by
  intro h
  have h1 : ‖Ω_K‖ = 1 := h.2.2.1
  have h2 : (0 : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) Ω_K = Ω_K := h.2.2.2.1
  rw [zero_apply] at h2
  rw [← h2, norm_zero] at h1
  exact zero_ne_one h1

end AGSPProperties

section Witnesses

/-- **Positive and negative AGSP and product-state witnesses on `ℂ² ⊗ ℂ²`.**
For the product state `Ω = e₀ ⊗ e₀` in `HilbertTensor ℂ H H` (`H = EuclideanSpace ℂ (Fin 2)`):
1. `‖Ω‖ = 1`, `schmidtRank Ω = 1`, and `entanglementEntropy Ω = 0`;
2. `K = |Ω⟩⟨Ω|` is a `(0, 0, 1)`-AGSP relative to `(Ω, Ω)`;
3. `0` is not an AGSP for any parameters `(δ, ε, D)`. -/
theorem exists_product_state_and_agsp_witness (δ ε : ℝ) (D : ℕ) :
    let H := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let Ω : HilbertTensor ℂ H H := tmul ℂ (e 0) (e 0)
    let K : HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H := InnerProductSpace.rankOne ℂ Ω Ω
    ‖Ω‖ = 1 ∧ schmidtRank Ω = 1 ∧ entanglementEntropy Ω = 0 ∧
      IsAGSP K Ω Ω 0 0 1 ∧
      ¬ IsAGSP (0 : HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H) Ω Ω δ ε D := by
  intro H e Ω K
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have hΩ_norm : ‖Ω‖ = 1 := by simp [Ω, he0]
  have hrank : schmidtRank Ω = 1 := by
    refine le_antisymm (schmidtRank_tmul_le_one (e 0) (e 0)) ?_
    by_contra! hlt
    have h0 : schmidtRank Ω = 0 := Order.lt_one_iff.mp hlt
    have hΩ0 : Ω = 0 := schmidtRank_eq_zero_iff.mp h0
    rw [hΩ0, norm_zero] at hΩ_norm
    exact zero_ne_one hΩ_norm
  have hent : entanglementEntropy Ω = 0 := entanglementEntropy_tmul_of_norm_eq_one he0 he0
  have hK_sa : IsSelfAdjoint K := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', InnerProductSpace.adjoint_rankOne]
  have hK_eig : K Ω = Ω := by
    simp [K, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hΩ_norm]
  have hK_exc : ‖K ∘L (ContinuousLinearMap.id ℂ _ - InnerProductSpace.rankOne ℂ Ω Ω)‖ ≤ 0 := by
    have hzero : K ∘L (ContinuousLinearMap.id ℂ _ - InnerProductSpace.rankOne ℂ Ω Ω) = 0 := by
      ext ψ
      rw [ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hΩ_norm]
      simp
    simp [hzero]
  have hK_rank : opSchmidtRank K ≤ 1 := by
    rw [show K = mapL (InnerProductSpace.rankOne ℂ (e 0) (e 0))
        (InnerProductSpace.rankOne ℂ (e 0) (e 0)) from rankOne_tmul_eq_mapL _ _ _ _]
    exact opSchmidtRank_mapL_le_one _ _
  refine ⟨hΩ_norm, hrank, hent,
    ⟨hK_sa, hΩ_norm, hΩ_norm, hK_eig, by simp, hK_exc, hK_rank⟩,
    not_isAGSP_zero Ω Ω δ ε D⟩

/-- **Maximally entangled Bell-state Schmidt spectrum and entropy witness on `ℂ² ⊗ ℂ²`.**
The Bell state `Ψ_bell = (√2)⁻¹ • (e₀ ⊗ e₀ + e₁ ⊗ e₁)` has unit norm, Schmidt coefficients
`schmidtCoeff Ψ_bell 0 = (Real.sqrt 2)⁻¹`, `schmidtCoeff Ψ_bell 1 = (Real.sqrt 2)⁻¹`, and
`schmidtCoeff Ψ_bell (j + 2) = 0` for all `j : ℕ`, and positive finite entanglement entropy
`entanglementEntropy Ψ_bell = ENNReal.ofReal (Real.log 2) > 0`. -/
theorem exists_bell_state_schmidtCoeff_and_entropy_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let Ψ_bell : HilbertTensor ℂ H H :=
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tmul ℂ (e 0) (e 0) + tmul ℂ (e 1) (e 1))
    ‖Ψ_bell‖ = 1 ∧
      schmidtCoeff Ψ_bell 0 = (Real.sqrt 2)⁻¹ ∧
      schmidtCoeff Ψ_bell 1 = (Real.sqrt 2)⁻¹ ∧
      (∀ j : ℕ, schmidtCoeff Ψ_bell (j + 2) = 0) ∧
      entanglementEntropy Ψ_bell = ENNReal.ofReal (Real.log 2) ∧
      0 < entanglementEntropy Ψ_bell := by
  intro H e Ψ_bell
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have he01 : ⟪e 0, e 1⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e 1, e 0⟫_ℂ = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc_norm : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    simp [c]
  have hc_mul : starRingEnd ℂ c * c = (2 : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [c, map_inv₀, Complex.conj_ofReal, ← mul_inv, hsq]
  have hbell_inner : ⟪Ψ_bell, Ψ_bell⟫_ℂ = 1 := by
    have hterm00 : ⟪tmul ℂ (e 0) (e 0), tmul ℂ (e 0) (e 0)⟫_ℂ = 1 := by
      simp [inner_self_eq_norm_sq_to_K, he0]
    have hterm11 : ⟪tmul ℂ (e 1) (e 1), tmul ℂ (e 1) (e 1)⟫_ℂ = 1 := by
      simp [inner_self_eq_norm_sq_to_K, he1]
    have hterm01 : ⟪tmul ℂ (e 0) (e 0), tmul ℂ (e 1) (e 1)⟫_ℂ = 0 := by simp [he01]
    have hterm10 : ⟪tmul ℂ (e 1) (e 1), tmul ℂ (e 0) (e 0)⟫_ℂ = 0 := by simp [he10]
    calc
      ⟪Ψ_bell, Ψ_bell⟫_ℂ =
          starRingEnd ℂ c * c * (1 + 0 + (0 + 1)) := by
            simp only [Ψ_bell, c, inner_smul_left, inner_smul_right, inner_add_left,
              inner_add_right, hterm00, hterm11, hterm01, hterm10]
            ring
      _ = 1 := by rw [hc_mul]; norm_num
  have hbell_norm : ‖Ψ_bell‖ = 1 := by
    have hsq : ‖Ψ_bell‖ ^ 2 = 1 := by
      have hre := congrArg RCLike.re hbell_inner
      rwa [inner_self_eq_norm_sq, RCLike.one_re] at hre
    nlinarith [norm_nonneg Ψ_bell]
  let bDual := ContinuousLinearMap.HilbertDual.hilbertBasis e.toHilbertBasis
  let T := ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Ψ_bell
  have hT_apply (i : Fin 2) : T (bDual i) = c • (⟪e i, e 0⟫_ℂ • e 0 + ⟪e i, e 1⟫_ℂ • e 1) := by
    simp only [T, Ψ_bell, bDual, c, map_smul, map_add,
      ContinuousLinearMap.HilbertDual.hilbertBasis_apply,
      OrthonormalBasis.coe_toHilbertBasis, _root_.add_apply, _root_.smul_apply,
      tmul_def, ContinuousLinearMap.bipartiteToHS_coe_tmul_apply]
    rw [ContinuousLinearMap.HilbertDual.toDualEquiv_apply_eval,
      ContinuousLinearMap.HilbertDual.toDualEquiv_apply_eval]
  have hT0 : T (bDual 0) = c • e 0 := by
    rw [hT_apply 0, he01, inner_self_eq_norm_sq_to_K, he0]; simp
  have hT1 : T (bDual 1) = c • e 1 := by
    rw [hT_apply 1, he10, inner_self_eq_norm_sq_to_K, he1]; simp
  have hpair : Pairwise fun i j : Fin 2 ↦ ⟪T (bDual i), T (bDual j)⟫_ℂ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [hT0, hT1, inner_smul_left, inner_smul_right, he01]
    · simp [hT0, hT1, inner_smul_left, inner_smul_right, he10]
    · exact absurd rfl hij
  have hnorm_T (i : Fin 2) : ‖T (bDual i)‖ = (Real.sqrt 2)⁻¹ := by
    fin_cases i
    · dsimp; rw [hT0, norm_smul, hc_norm, he0, mul_one]
    · dsimp; rw [hT1, norm_smul, hc_norm, he1, mul_one]
  let r : Fin 2 → ℝ := fun i ↦ ‖T (bDual i)‖
  have hr_bdd : BddAbove (Set.range r) :=
    ⟨(Real.sqrt 2)⁻¹, by rintro _ ⟨i, rfl⟩; exact (hnorm_T i).le⟩
  have hr0_nonneg : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have hrearr0 : TauCeti.decreasingRearrangement r 0 = (Real.sqrt 2)⁻¹ := by
    refine le_antisymm
      (TauCeti.decreasingRearrangement_le_of_card_le hr0_nonneg (s := ∅) (by simp)
        fun i _ ↦ (hnorm_T i).le)
      (TauCeti.le_decreasingRearrangement hr_bdd (s := {0}) (by simp)
        fun i _ ↦ (hnorm_T i).ge)
  have hrearr1 : TauCeti.decreasingRearrangement r 1 = (Real.sqrt 2)⁻¹ := by
    refine le_antisymm
      (TauCeti.decreasingRearrangement_le_of_card_le hr0_nonneg (s := ∅) (by simp)
        fun i _ ↦ (hnorm_T i).le)
      (TauCeti.le_decreasingRearrangement hr_bdd (s := Finset.univ) (by simp)
        fun i _ ↦ (hnorm_T i).ge)
  have hrearr_tail (j : ℕ) : TauCeti.decreasingRearrangement r (j + 2) = 0 := by
    refine le_antisymm
      (TauCeti.decreasingRearrangement_le_of_card_le le_rfl (s := Finset.univ) (by simp)
        fun i hi ↦ False.elim (hi (Finset.mem_univ i)))
      (TauCeti.decreasingRearrangement_nonneg (j + 2))
  have hs0 : schmidtCoeff Ψ_bell 0 = (Real.sqrt 2)⁻¹ := by
    rw [schmidtCoeff_apply, bDual.singularValue_eq_decreasingRearrangement hpair 0]
    exact hrearr0
  have hs1 : schmidtCoeff Ψ_bell 1 = (Real.sqrt 2)⁻¹ := by
    rw [schmidtCoeff_apply, bDual.singularValue_eq_decreasingRearrangement hpair 1]
    exact hrearr1
  have hstail (j : ℕ) : schmidtCoeff Ψ_bell (j + 2) = 0 := by
    rw [schmidtCoeff_apply, bDual.singularValue_eq_decreasingRearrangement hpair (j + 2)]
    exact hrearr_tail j
  have hent : entanglementEntropy Ψ_bell = ENNReal.ofReal (Real.log 2) := by
    rw [entanglementEntropy_def, tsum_eq_sum (s := Finset.range 2) (fun n hn ↦ by
      have hn2 : 2 ≤ n := by
        rw [Finset.mem_range, not_lt] at hn
        exact hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      rw [hstail j]
      simp)]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1]
    have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    have hterm : Real.negMulLog (((Real.sqrt 2)⁻¹) ^ 2) = Real.log 2 / 2 := by
      rw [hsq2, Real.negMulLog_def]
      dsimp only
      rw [Real.log_inv]
      ring
    have hnn : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg one_le_two) (by norm_num)
    rw [hterm, ← ENNReal.ofReal_add hnn hnn, add_halves]
  exact ⟨hbell_norm, hs0, hs1, hstail, hent,
    hent ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)⟩

end Witnesses

end HilbertTensor
