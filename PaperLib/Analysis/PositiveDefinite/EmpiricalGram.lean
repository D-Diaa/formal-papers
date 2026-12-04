module

public import PaperLib.Analysis.PositiveDefinite.MercerEigenProjection
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Empirical Gram Matrices and Shawe-Taylor Trace-Tail Bounds

This module develops the Shawe-Taylor–Williams–Cristianini–Kandola expected empirical Gram
eigenvalue tail bound for continuous positive-semidefinite kernels `K : C(X × X, ℝ)` on compact
metric spaces `X`:

1. **Normalized empirical Gram matrices**: `MeasureTheory.normalizedGramMatrix K x` equals
   `(n : ℝ)⁻¹ • [K (x i, x j)]`, together with its positive-semidefiniteness on all finite sample
   tuples `x : Fin n → X`.
2. **Shawe-Taylor expected trace-tail bound**: for any Borel probability measure `ρ` on `X`,
   `n : ℕ`, and cutoff `k : ℕ`,
   `𝔼_{X ~ ρ^⊗n}[∑_{j ≥ k} λ_j(B_n(X))] ≤ ∑' j, T_{K, ρ}.singularValue (k + j)`.
3. **Concrete rank-two witness on `[0, 1]`**: explicit verification on `Set.Icc (0 : ℝ) 1` with
   uniform `P`, triangular `dρ = 2x dP`, and `K (x, y) = 1 + (2x - 1)(2y - 1)`.

## Main declarations

* `MeasureTheory.normalizedGramMatrix`,
  `MeasureTheory.normalizedGramMatrix_def`,
  `MeasureTheory.normalizedGramMatrix_apply`,
  `MeasureTheory.normalizedGramMatrix_posSemidef`: normalized empirical Gram matrices.
* `MeasureTheory.integral_sum_tail_eigenvalues₀_normalizedGramMatrix_le`: Shawe-Taylor expected
  empirical Gram trace-tail bound.
* `MeasureTheory.empiricalGram_unitIcc_witness`: concrete rank-two witness on `[0, 1]`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Finset Function InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

namespace MeasureTheory

/-! ### 1. Normalized Empirical Gram Matrices -/

section NormalizedGram

variable {X : Type*} [TopologicalSpace X]

/-- The `n × n` normalized empirical Gram matrix `(n : ℝ)⁻¹ • [K (x i, x j)]_{i, j}` of a
continuous kernel `K : C(X × X, ℝ)` at sample tuple `x : Fin n → X`. -/
def normalizedGramMatrix (K : C(X × X, ℝ)) {n : ℕ} (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ)⁻¹) • Matrix.of fun i j ↦ K (x i, x j)

/-- Unfolding formula for `MeasureTheory.normalizedGramMatrix`. -/
theorem normalizedGramMatrix_def (K : C(X × X, ℝ)) {n : ℕ} (x : Fin n → X) :
    normalizedGramMatrix K x = ((n : ℝ)⁻¹) • Matrix.of fun i j ↦ K (x i, x j) := rfl

/-- Entrywise evaluation of `MeasureTheory.normalizedGramMatrix`. -/
@[simp, grind =]
theorem normalizedGramMatrix_apply (K : C(X × X, ℝ)) {n : ℕ} (x : Fin n → X) (i j : Fin n) :
    normalizedGramMatrix K x i j = (n : ℝ)⁻¹ * K (x i, x j) := rfl

/-- When `K : C(X × X, ℝ)` is positive semidefinite on all finite configurations, its normalized
empirical Gram matrix `normalizedGramMatrix K x` is positive semidefinite for every sample tuple
`x : Fin n → X`. -/
theorem normalizedGramMatrix_posSemidef (K : C(X × X, ℝ))
    (hK_psd : ∀ (m : ℕ) (y : Fin m → X), (Matrix.of fun i j ↦ K (y i, y j)).PosSemidef)
    {n : ℕ} (x : Fin n → X) :
    (normalizedGramMatrix K x).PosSemidef :=
  (hK_psd n x).smul (inv_nonneg.2 (Nat.cast_nonneg n))

end NormalizedGram

/-! ### 2. Shawe-Taylor Expected Empirical Gram Trace-Tail Bound -/

section ShaweTaylor

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma continuousMap_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_sum_fun {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_finset_sum_eq_sum_range_decreasingRearrangement {s : Type*} {mu : s → ℝ}
    (hmu_nn : ∀ i, 0 ≤ mu i) (hnull : Tendsto mu cofinite (𝓝 0)) (k : ℕ) :
    ∃ F : Finset s, F.card ≤ k ∧ (∀ i ∈ F, 0 < mu i) ∧
      ∑ i ∈ F, mu i = ∑ m ∈ Finset.range k, TauCeti.decreasingRearrangement mu m := by
  classical
  let r : ℕ → ℝ := TauCeti.decreasingRearrangement mu
  have hbdd : BddAbove (Set.range mu) := hnull.bddAbove_range_of_cofinite
  have hr_nn (m : ℕ) : 0 ≤ r m := TauCeti.decreasingRearrangement_nonneg m
  rcases eq_or_lt_of_le (hr_nn k) with hrk0 | hrk_pos
  · have hS_fin : {i : s | 0 < mu i}.Finite := by
      by_contra hinf
      obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      have hpos : 0 < r k := (TauCeti.lt_decreasingRearrangement_iff hbdd le_rfl k).2
        ⟨t, ht_card, fun i hi ↦ ht_sub hi⟩
      linarith
    let F : Finset s := hS_fin.toFinset
    have hF_card : F.card ≤ k := by
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
      have hpos : 0 < r k := (TauCeti.lt_decreasingRearrangement_iff hbdd le_rfl k).2
        ⟨t, ht_card, fun i hi ↦ hS_fin.mem_toFinset.1 (ht_sub hi)⟩
      linarith
    have hmu_zero (i : s) (hi : i ∉ F) : mu i = 0 := by
      have hnot : ¬ 0 < mu i := fun h ↦ hi (hS_fin.mem_toFinset.2 h)
      exact le_antisymm (not_lt.1 hnot) (hmu_nn i)
    have hmu_sum : Summable mu := summable_of_ne_finset_zero fun i hi ↦ hmu_zero i hi
    have hr_sum : Summable r :=
      (TauCeti.summable_decreasingRearrangement_iff hmu_nn hnull).2 hmu_sum
    have hr_zero (m : ℕ) (hm : k ≤ m) : r m = 0 :=
      le_antisymm ((TauCeti.antitone_decreasingRearrangement hm).trans hrk0.symm.le) (hr_nn m)
    refine ⟨F, hF_card, fun i hi ↦ hS_fin.mem_toFinset.1 hi, ?_⟩
    have hsum_F : ∑' i : s, mu i = ∑ i ∈ F, mu i := tsum_eq_sum hmu_zero
    have htail_zero : ∑' m : ℕ, r (m + k) = 0 :=
      (hasSum_zero.congr_fun fun m ↦ hr_zero (m + k) (Nat.le_add_left k m)).tsum_eq
    rw [← hsum_F, ← TauCeti.tsum_decreasingRearrangement hmu_nn hnull,
      ← hr_sum.sum_add_tsum_nat_add k, htail_zero, add_zero]
  · have hS0_fin : {i : s | r k ≤ mu i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hnull.eventually_lt_const hrk_pos
    let S₀ : Finset s := hS0_fin.toFinset
    have hk_lt : k < S₀.card := by
      by_contra hle
      rw [not_lt] at hle
      have hT_fin : {i : s | r k / 2 ≤ mu i}.Finite := by
        simpa only [Filter.eventually_cofinite, not_lt] using
          hnull.eventually_lt_const (half_pos hrk_pos)
      let T : Finset s := hT_fin.toFinset
      let a : ℝ :=
        if h : (T \ S₀).Nonempty then ((T \ S₀).image mu).max' (h.image mu) else r k / 2
      have ha_nn : 0 ≤ a := by
        dsimp only [a]; split_ifs with h
        · obtain ⟨i, hi⟩ := h
          exact le_trans (half_pos hrk_pos).le
            ((hT_fin.mem_toFinset.1 (Finset.mem_sdiff.1 hi).1).trans
              (Finset.le_max' _ _ (Finset.mem_image_of_mem mu hi)))
        · exact (half_pos hrk_pos).le
      have ha_lt : a < r k := by
        dsimp only [a]; split_ifs with h
        · obtain ⟨_, hi, hmax_eq⟩ := Finset.mem_image.1 (Finset.max'_mem _ (h.image mu))
          rw [← hmax_eq]
          exact not_le.1 fun hge ↦ (Finset.mem_sdiff.1 hi).2 (hS0_fin.mem_toFinset.2 hge)
        · exact half_lt_self hrk_pos
      have ha_bd (i : s) (hi : i ∉ S₀) : mu i ≤ a := by
        by_cases hiT : i ∈ T
        · have hne : (T \ S₀).Nonempty := ⟨i, Finset.mem_sdiff.2 ⟨hiT, hi⟩⟩
          dsimp only [a]; split_ifs
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem mu (Finset.mem_sdiff.2 ⟨hiT, hi⟩))
        · have hlt_half : mu i < r k / 2 := not_le.1 fun hge ↦ hiT (hT_fin.mem_toFinset.2 hge)
          have hhalf_le : r k / 2 ≤ a := by
            dsimp only [a]; split_ifs with h
            · obtain ⟨j, hj⟩ := h
              exact (hT_fin.mem_toFinset.1 (Finset.mem_sdiff.1 hj).1).trans
                (Finset.le_max' _ _ (Finset.mem_image_of_mem mu hj))
            · exact le_rfl
          exact hlt_half.le.trans hhalf_le
      have := TauCeti.decreasingRearrangement_le_of_card_le ha_nn hle ha_bd
      linarith
    let e₀ : Fin S₀.card ≃ S₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₀)).symm
    let f₀ : Fin S₀.card → ℝ := fun m ↦ mu (e₀ m).1
    let σ := Tuple.sortDesc f₀
    have hr_eq (m : Fin S₀.card) : r m.1 = f₀ (σ m) := by
      have hfm_ge : r k ≤ f₀ (σ m) := hS0_fin.mem_toFinset.1 (e₀ (σ m)).2
      refine le_antisymm ?_ ?_
      · let U : Finset s := (Finset.univ.filter fun j : Fin S₀.card ↦ j < m).image
          fun j ↦ (e₀ (σ j)).1
        have hU_card : U.card ≤ m.1 := by
          refine Finset.card_image_le.trans ?_
          have hsub : Finset.univ.filter (fun j : Fin S₀.card ↦ j < m) =
              Finset.univ.image (fun j : Fin m.1 ↦ ⟨j.1, by omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Fin.ext_iff]
            exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩,
              fun ⟨a, ha⟩ ↦ Fin.lt_def.2 (by rw [← ha]; exact a.2)⟩
          rw [hsub, Finset.card_image_of_injective]
          · simp
          · intro a b hab; ext; simpa using congrArg Fin.val hab
        refine TauCeti.decreasingRearrangement_le_of_card_le (hrk_pos.le.trans hfm_ge) hU_card
          fun i hiU ↦ ?_
        by_cases hiS : i ∈ S₀
        · let j : Fin S₀.card := σ.symm (e₀.symm ⟨i, hiS⟩)
          have hj_nlt : ¬ j < m := fun hjm ↦ hiU <| Finset.mem_image.2
            ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjm⟩, by simp [j]⟩
          have heq : mu i = f₀ (σ j) := by simp [f₀, j]
          rw [heq]
          exact Tuple.antitone_sortDesc f₀ (not_lt.1 hj_nlt)
        · have hlt_rk : mu i < r k := not_le.1 fun hge ↦ hiS (hS0_fin.mem_toFinset.2 hge)
          exact hlt_rk.le.trans hfm_ge
      · let T : Finset s := (Finset.univ.filter fun j : Fin S₀.card ↦ j ≤ m).image
          fun j ↦ (e₀ (σ j)).1
        have hinj : Function.Injective (fun j : Fin S₀.card ↦ (e₀ (σ j)).1) :=
          Subtype.val_injective.comp (e₀.injective.comp σ.injective)
        have hT_card : T.card = m.1 + 1 := by
          rw [Finset.card_image_of_injective _ hinj]
          have hsub : Finset.univ.filter (fun j : Fin S₀.card ↦ j ≤ m) =
              Finset.univ.image (fun j : Fin (m.1 + 1) ↦ ⟨j.1, by omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Fin.ext_iff]
            exact ⟨fun hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩,
              fun ⟨a, ha⟩ ↦ Fin.le_def.2 (by rw [← ha]; exact Nat.lt_succ_iff.1 a.2)⟩
          rw [hsub, Finset.card_image_of_injective]
          · simp
          · intro a b hab; ext; simpa using congrArg Fin.val hab
        refine TauCeti.le_decreasingRearrangement hbdd hT_card fun i hiT ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hiT
        exact Tuple.antitone_sortDesc f₀ (Finset.mem_filter.1 hj).2
    let pick : Fin k → s := fun j ↦ (e₀ (σ ⟨j.1, j.2.trans hk_lt⟩)).1
    have hpick_inj : Function.Injective pick := fun a b hab ↦ by
      have h1 := σ.injective (e₀.injective (Subtype.ext hab))
      ext; simpa using congrArg Fin.val h1
    let F : Finset s := Finset.univ.image pick
    refine ⟨F, (Finset.card_image_of_injective _ hpick_inj).trans_le (by simp), fun i hi ↦ ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
      exact hrk_pos.trans_le (hS0_fin.mem_toFinset.1 (e₀ (σ ⟨j.1, j.2.trans hk_lt⟩)).2)
    · rw [Finset.sum_image (fun a _ b _ h ↦ hpick_inj h)]
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ (hr_eq ⟨j.1, j.2.trans hk_lt⟩).symm

/-- **Shawe-Taylor–Williams–Cristianini–Kandola empirical Gram trace-tail bound**: for any Borel
probability measure `ρ` on a compact metric space `X`, continuous positive-semidefinite kernel
`K : C(X × X, ℝ)`, sample size `n : ℕ`, and cutoff `k : ℕ`, the expected eigenvalue tail sum of the
normalized random Gram matrix `B_n(X) = n⁻¹ [K(X_i, X_j)]` under `ρ^⊗n` satisfies
`𝔼_{X ~ ρ^⊗n}[∑_{j ≥ k} λ_j(B_n(X))] ≤ ∑' j, T_{K, ρ}.singularValue (k + j)`. -/
theorem integral_sum_tail_eigenvalues₀_normalizedGramMatrix_le
    {ρ : Measure X} [IsProbabilityMeasure ρ] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (m : ℕ) (y : Fin m → X), (Matrix.of fun i j ↦ K (y i, y j)).PosSemidef)
    (n k : ℕ) :
    ∫ x : Fin n → X,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ k ≤ j.1),
          ((normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ j)
      ∂(Measure.pi fun _ : Fin n ↦ ρ) ≤
      ∑' j : ℕ,
        ((hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue (k + j) : ℝ) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hfilt : Finset.univ.filter (fun j : Fin (Fintype.card (Fin 0)) ↦ k ≤ j.1) = ∅ := by
      ext j; exact Fin.elim0 (j.cast (Fintype.card_fin 0))
    simp only [hfilt, Finset.sum_empty, integral_zero]
    exact tsum_nonneg fun _ ↦ NNReal.coe_nonneg _
  set T_ρ : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ := hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)
  obtain ⟨s, b, mu, hmu_nn, hnull, hTb, -, hsing⟩ :=
    exists_hilbertBasis_hilbertSchmidtIntegralCLM (μ := ρ) hK_psd
  have hsing_sum : Summable fun m : ℕ ↦ (T_ρ.singularValue m : ℝ) :=
    summable_singularValue_hilbertSchmidtIntegralCLM hK_psd
  have htsum_eq : ∑' m : ℕ, (T_ρ.singularValue m : ℝ) = ∫ y, K (y, y) ∂ρ :=
    tsum_singularValue_hilbertSchmidtIntegralCLM_eq hK_psd
  obtain ⟨F, hF_card, hF_pos, hF_sum⟩ :=
    exists_finset_sum_eq_sum_range_decreasingRearrangement hmu_nn hnull k
  simp_rw [← hsing] at hF_sum
  obtain ⟨H, _, _, _, kx, ψ, hkx_cont, hkx_inner, hψ_ortho, hψ_int⟩ :=
    exists_rkhs_eigenProjection_of_posSemidef hK_psd b mu hTb F hF_pos
  let P_U : H → H := fun u ↦ ∑ i : F, ⟪ψ i, u⟫_ℝ • ψ i
  let Q_U : H → H := fun u ↦ u - P_U u
  have hPU_cont : Continuous P_U :=
    continuous_sum_fun _ fun i _ ↦ (continuous_const.inner continuous_id).smul continuous_const
  have hQU_cont : Continuous Q_U := continuous_id.sub hPU_cont
  have hPU_inner (u₁ u₂ : H) : ⟪P_U u₁, u₂⟫_ℝ = ∑ i : F, ⟪ψ i, u₁⟫_ℝ * ⟪ψ i, u₂⟫_ℝ := by
    dsimp only [P_U]; simp only [sum_inner, real_inner_smul_left]
  have hPU_PU (u₁ u₂ : H) : ⟪P_U u₁, P_U u₂⟫_ℝ = ∑ i : F, ⟪ψ i, u₁⟫_ℝ * ⟪ψ i, u₂⟫_ℝ := by
    dsimp only [P_U]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [hψ_ortho.inner_eq_zero hji, mul_zero, mul_zero])
        (fun hni ↦ absurd hi hni),
      real_inner_self_eq_norm_sq, hψ_ortho.1 i, one_pow, mul_one, mul_comm]
  have hinner_split (u₁ u₂ : H) : ⟪u₁, u₂⟫_ℝ = ⟪P_U u₁, P_U u₂⟫_ℝ + ⟪Q_U u₁, Q_U u₂⟫_ℝ := by
    dsimp only [Q_U]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      show ⟪u₁, P_U u₂⟫_ℝ = ⟪P_U u₂, u₁⟫_ℝ from real_inner_comm _ _,
      hPU_inner u₂ u₁, hPU_inner u₁ u₂, hPU_PU u₁ u₂]
    have hsym : ∑ i : F, ⟪ψ i, u₂⟫_ℝ * ⟪ψ i, u₁⟫_ℝ = ∑ i : F, ⟪ψ i, u₁⟫_ℝ * ⟪ψ i, u₂⟫_ℝ :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hQU_norm_sq (y : X) : ‖Q_U (kx y)‖ ^ 2 = K (y, y) - ∑ i : F, ⟪ψ i, kx y⟫_ℝ ^ 2 := by
    have h1 := hinner_split (kx y) (kx y)
    rw [hkx_inner y y, hPU_PU, real_inner_self_eq_norm_sq] at h1
    simp_rw [← sq] at h1
    linarith
  have hQU_int : ∫ y, ‖Q_U (kx y)‖ ^ 2 ∂ρ = ∑' j : ℕ, (T_ρ.singularValue (k + j) : ℝ) := by
    have hdiag_int : Integrable (fun y ↦ K (y, y)) ρ :=
      continuousMap_integrable ⟨_, K.continuous.comp (continuous_id.prodMk continuous_id)⟩
    have hterm_int (i : F) : Integrable (fun y ↦ ⟪ψ i, kx y⟫_ℝ ^ 2) ρ :=
      continuousMap_integrable ⟨_, (continuous_const.inner hkx_cont).pow 2⟩
    have hsum_int : Integrable (fun y ↦ ∑ i : F, ⟪ψ i, kx y⟫_ℝ ^ 2) ρ :=
      integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
    rw [show (fun y ↦ ‖Q_U (kx y)‖ ^ 2) = fun y ↦ K (y, y) - ∑ i : F, ⟪ψ i, kx y⟫_ℝ ^ 2 from
        funext hQU_norm_sq,
      integral_sub hdiag_int hsum_int, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    have hF_sum' : ∑ i : F, mu i.1 = ∑ i ∈ F, mu i := Finset.sum_coe_sort F mu
    have hswap : (∑' i : ℕ, (T_ρ.singularValue (i + k) : ℝ)) =
        ∑' j : ℕ, (T_ρ.singularValue (k + j) : ℝ) := tsum_congr fun j ↦ by rw [add_comm]
    dsimp only [T_ρ] at hsing_sum htsum_eq hswap ⊢
    simp_rw [hψ_int, hF_sum', hF_sum, ← htsum_eq, ← hsing_sum.sum_add_tsum_nat_add k, hswap]
    ring
  let P_mat (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
    ((n : ℝ)⁻¹) • Matrix.of fun a b ↦ ⟪P_U (kx (x a)), P_U (kx (x b))⟫_ℝ
  let R_mat (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
    ((n : ℝ)⁻¹) • Matrix.of fun a b ↦ ⟪Q_U (kx (x a)), Q_U (kx (x b))⟫_ℝ
  have hsplit_mat (x : Fin n → X) : normalizedGramMatrix K x = P_mat x + R_mat x := by
    ext a b
    simp only [normalizedGramMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, ← mul_add, P_mat, R_mat]
    rw [← hkx_inner (x a) (x b), hinner_split]
  have hR_psd (x : Fin n → X) : (R_mat x).PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext a b; simp [Matrix.conjTranspose_apply, real_inner_comm]
    · have hquad : star c ⬝ᵥ ((Matrix.of fun a b ↦ ⟪Q_U (kx (x a)), Q_U (kx (x b))⟫_ℝ) *ᵥ c) =
          ‖∑ a : Fin n, c a • Q_U (kx (x a))‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
          conj_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hquad]; exact sq_nonneg _
  have hP_rank (x : Fin n → X) : (P_mat x).rank ≤ k := by
    let M : Matrix F (Fin n) ℝ := Matrix.of fun i a ↦ ⟪ψ i, kx (x a)⟫_ℝ
    have hP_eq : P_mat x = ((n : ℝ)⁻¹) • (Mᵀ * M) := by
      ext a b
      simp only [P_mat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, M, hPU_PU]
    rw [hP_eq, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (IsUnit.mem_nonZeroDivisors (Ne.isUnit (inv_ne_zero (Nat.cast_ne_zero.2 hn0)))),
      Matrix.rank_transpose_mul_self]
    exact (Matrix.rank_le_card_height M).trans (by simpa only [Fintype.card_coe] using hF_card)
  have hdet_le (x : Fin n → X) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ k ≤ j.1),
          (normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ j ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Q_U (kx (x i))‖ ^ 2 := by
    have hsub_rank : (normalizedGramMatrix K x - R_mat x).rank ≤ k := by
      rw [hsplit_mat x, add_sub_cancel_right]; exact hP_rank x
    let S_filt := Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ k ≤ j.1)
    have hterm_le (j : Fin (Fintype.card (Fin n))) (hj : j ∈ S_filt) :
        (normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ j ≤
          (hR_psd x).isHermitian.eigenvalues₀ ⟨j.1 - k, by omega⟩ :=
      (normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀_le_of_rank_sub_le
        (hR_psd x).isHermitian hsub_rank (i := ⟨j.1 - k, by omega⟩) (k := j) <| by
        have hjk : k ≤ j.1 := (Finset.mem_filter.1 hj).2
        dsimp only; omega
    have hinj : ∀ j₁ ∈ S_filt, ∀ j₂ ∈ S_filt,
        (⟨j₁.1 - k, by omega⟩ : Fin (Fintype.card (Fin n))) = ⟨j₂.1 - k, by omega⟩ →
          j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have h1 : k ≤ j₁.1 := (Finset.mem_filter.1 hj₁).2
      have h2 : k ≤ j₂.1 := (Finset.mem_filter.1 hj₂).2
      have hv : j₁.1 - k = j₂.1 - k := congrArg Fin.val heq
      ext; omega
    let g : Fin (Fintype.card (Fin n)) → Fin (Fintype.card (Fin n)) := fun j ↦ ⟨j.1 - k, by omega⟩
    calc ∑ j ∈ S_filt, (normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ j
        ≤ ∑ j ∈ S_filt, (hR_psd x).isHermitian.eigenvalues₀ (g j) :=
          Finset.sum_le_sum hterm_le
      _ = ∑ i ∈ S_filt.image g, (hR_psd x).isHermitian.eigenvalues₀ i :=
          (Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ hinj j₁ hj₁ j₂ hj₂ h).symm
      _ ≤ ∑ i : Fin (Fintype.card (Fin n)), (hR_psd x).isHermitian.eigenvalues₀ i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hR_psd x).eigenvalues₀_nonneg i
      _ = (R_mat x).trace := by
          symm
          rw [(hR_psd x).isHermitian.trace_eq_sum_eigenvalues]
          refine (Fintype.sum_equiv
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))) _ _ fun i ↦ ?_).symm
          simp only [RCLike.ofReal_real_eq_id, id_eq]
          rw [(hR_psd x).isHermitian.eigenvalues_apply_equivOfCardEq i]
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Q_U (kx (x i))‖ ^ 2 := by
          simp only [R_mat, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply,
            smul_eq_mul, real_inner_self_eq_norm_sq, ← Finset.mul_sum]
  let πρ : Measure (Fin n → X) := Measure.pi fun _ ↦ ρ
  have hint_lhs : Integrable (fun x : Fin n → X ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ k ≤ j.1),
        (normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ j) πρ := by
    have hmat_cont : Continuous fun x : Fin n → X ↦
        (⟨normalizedGramMatrix K x, (normalizedGramMatrix_posSemidef K hK_psd x).isHermitian⟩ :
          {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian}) := by
      refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
      exact continuous_const.mul
        (K.continuous.comp ((continuous_apply i).prodMk (continuous_apply j)))
    have heig_cont (j : Fin (Fintype.card (Fin n))) : Continuous fun x : Fin n → X ↦
        (normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ j :=
      (continuous_apply j).comp (Matrix.continuous_eigenvalues₀.comp hmat_cont)
    exact continuousMap_integrable (ν := πρ)
      ⟨_, continuous_sum_fun (Finset.univ.filter fun j : Fin (Fintype.card (Fin n)) ↦ k ≤ j.1)
        fun j _ ↦ heig_cont j⟩
  have hint_rhs : Integrable (fun x : Fin n → X ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Q_U (kx (x i))‖ ^ 2)
      πρ :=
    continuousMap_integrable (ν := πρ) ⟨_, continuous_const.mul (continuous_sum_fun _ fun i _ ↦
      ((hQU_cont.comp (hkx_cont.comp (continuous_apply i))).norm).pow 2)⟩
  have hpi_le := integral_mono hint_lhs hint_rhs hdet_le
  have hpi_rhs : ∫ x : Fin n → X, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Q_U (kx (x i))‖ ^ 2) ∂πρ =
      ∫ y, ‖Q_U (kx y)‖ ^ 2 ∂ρ := by
    have hterm_int (i : Fin n) : Integrable (fun x : Fin n → X ↦ ‖Q_U (kx (x i))‖ ^ 2) πρ :=
      continuousMap_integrable (ν := πρ)
        ⟨_, ((hQU_cont.comp (hkx_cont.comp (continuous_apply i))).norm).pow 2⟩
    have heval (i : Fin n) :
        ∫ x : Fin n → X, ‖Q_U (kx (x i))‖ ^ 2 ∂πρ = ∫ y, ‖Q_U (kx y)‖ ^ 2 ∂ρ := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ρ) i
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        ((hQU_cont.comp hkx_cont).norm.pow 2).aestronglyMeasurable]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
    simp_rw [heval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hnR, one_mul]
  exact hpi_le.trans_eq (hpi_rhs.trans hQU_int)


end ShaweTaylor

/-! ### 3. Concrete Rank-Two Witness on `[0, 1]` -/

section Witness

private lemma intervalIntegral_poly_zero_one {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : Continuous g') :
    ∫ x in (0 : ℝ)..1, g' x = g 1 - g 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hg x (by simpa only [Set.uIcc_of_le zero_le_one] using hx))
    (hg'_cont.intervalIntegrable 0 1)

/-- **Concrete rank-two expected Gram trace-tail witness on `[0, 1]`**:
for the uniform probability measure `P` on `Set.Icc (0 : ℝ) 1`, the triangular probability measure
`dρ = 2 x dP` (`ρ ≪ P`, `dρ/dP ≤ 2`), and the continuous positive-semidefinite rank-two kernel
`K (x, y) = 1 + (2 * x - 1) * (2 * y - 1)`:
1. `P` and `ρ` are probability measures with `ρ ≪ P` and `∀ᵐ x ∂P, (ρ.rnDeriv P x).toReal ≤ 2`;
2. `K` is positive semidefinite on all finite configurations and `T_{K, ρ}` has exact rank `2`
   (`0 < singularValue 1 ≤ singularValue 0` and `singularValue 2 = 0`) with trace `4 / 3`;
3. at `n = 2`, `x₀ = ![0, 1]`, `normalizedGramMatrix K x₀ = 1`, while the expected tail eigenvalue
   `𝔼_{X ~ ρ^⊗2}[λ_1(B_2(X))]` is bounded above by `(T_{K, ρ}.singularValue 1 : ℝ)`. -/
theorem empiricalGram_unitIcc_witness :
    let P : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
    let ρ : Measure (Set.Icc (0 : ℝ) 1) := P.withDensity (fun x ↦ ENNReal.ofReal (2 * x.1))
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun p ↦ 1 + (2 * p.1.1 - 1) * (2 * p.2.1 - 1),
        continuous_const.add ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)
          |>.sub continuous_const).mul
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd)
            |>.sub continuous_const))⟩
    ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure ρ)
      (hK_psd : ∀ (m : ℕ) (y : Fin m → Set.Icc (0 : ℝ) 1),
        (Matrix.of fun i j ↦ K (y i, y j)).PosSemidef),
      ρ ≪ P ∧ (∀ᵐ x ∂P, (ρ.rnDeriv P x).toReal ≤ 2) ∧
      0 < ((hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue 1 : ℝ) ∧
      ((hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue 2 : ℝ) = 0 ∧
      ∑' j : ℕ, ((hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue j : ℝ) =
        4 / 3 ∧
      normalizedGramMatrix K ![⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩] = 1 ∧
      ∫ x : Fin 2 → Set.Icc (0 : ℝ) 1,
          ((normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ ⟨1, by decide⟩)
        ∂(Measure.pi fun _ : Fin 2 ↦ ρ) ≤
        ((hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)).singularValue 1 : ℝ) := by
  intro P ρ K
  have hP_univ : P Set.univ = 1 := by
    change Measure.comap Subtype.val volume Set.univ = 1
    rw [comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have h2x_meas : Measurable fun x : Set.Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (2 * x.1) :=
    (continuous_const.mul continuous_subtype_val).measurable.ennreal_ofReal
  have hint_P_eq (p : ℝ → ℝ) :
      ∫ x : Set.Icc (0 : ℝ) 1, p x.1 ∂P = ∫ x in (0 : ℝ)..1, p x :=
    integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one (g' := p) (fun _ ↦ rfl)
  have h2x_int_val : ∫ x : Set.Icc (0 : ℝ) 1, (2 * x.1) ∂P = 1 := by
    rw [hint_P_eq (fun t ↦ 2 * t)]
    have hi : ∫ x in (0 : ℝ)..1, (2 * x) = (1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 :=
      intervalIntegral_poly_zero_one
        (fun x _ ↦ (hasDerivAt_pow 2 x).congr_deriv (by ring))
        (continuous_const.mul continuous_id)
    linarith
  have hρ_univ : ρ Set.univ = 1 := by
    dsimp only [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ 2 * x.1) P :=
      continuousMap_integrable ⟨_, continuous_const.mul continuous_subtype_val⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg two_pos.le x.2.1),
      h2x_int_val, ENNReal.ofReal_one]
  have hρ_prob : IsProbabilityMeasure ρ := ⟨hρ_univ⟩
  have hK_psd : ∀ (m : ℕ) (y : Fin m → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun i j ↦ K (y i, y j)).PosSemidef := fun m y ↦ by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext i j; simp [Matrix.conjTranspose_apply, K]; ring
    · have hterm (i j : Fin m) : c i * (K (y i, y j) * c j) =
          c i * c j + (c i * (2 * (y i).1 - 1)) * (c j * (2 * (y j).1 - 1)) := by
        simp only [K, ContinuousMap.coe_mk]; ring
      have hquad : star c ⬝ᵥ ((Matrix.of fun i j ↦ K (y i, y j)) *ᵥ c) =
          (∑ i, c i) ^ 2 + (∑ i, c i * (2 * (y i).1 - 1)) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
          conj_trivial, Finset.mul_sum, sq, Finset.sum_mul]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm]
      rw [hquad]; positivity
  have hρP : ρ ≪ P := withDensity_absolutelyContinuous P _
  have hrn : ∀ᵐ x ∂P, (ρ.rnDeriv P x).toReal ≤ 2 := by
    filter_upwards [Measure.rnDeriv_withDensity P h2x_meas] with x hx
    rw [hx, ENNReal.toReal_ofReal (mul_nonneg two_pos.le x.2.1)]
    nlinarith [x.2.2]
  set T_ρ : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ := hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ)
  let f₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  let f₁ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ 2 * x.1 - 1, (continuous_const.mul continuous_subtype_val).sub continuous_const⟩
  let u₀ : Lp ℝ 2 ρ := f₀.toLp 2 ρ ℝ
  let u₁ : Lp ℝ 2 ρ := f₁.toLp 2 ρ ℝ
  have hint_ρ_eq (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
      ∫ x, g x ∂ρ = ∫ x, g x * (2 * x.1) ∂P := by
    rw [← integral_toReal_rnDeriv_mul hρP]
    refine integral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity P h2x_meas] with x hx
    rw [hx, ENNReal.toReal_ofReal (mul_nonneg two_pos.le x.2.1)]; ring
  have hinner_f (g h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
      ⟪g.toLp 2 ρ ℝ, h.toLp 2 ρ ℝ⟫_ℝ = ∫ x, g x * h x * (2 * x.1) ∂P := by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans
      (hint_ρ_eq ⟨fun x ↦ g x * h x, g.continuous.mul h.continuous⟩)
    filter_upwards [g.coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ),
      h.coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ)] with x hg hh
    rw [hg, hh, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have hu₀₀ : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [hinner_f f₀ f₀]
    simpa [f₀] using h2x_int_val
  have hu₀₁ : ⟪u₀, u₁⟫_ℝ = 1 / 3 := by
    rw [hinner_f f₀ f₁]
    have hfun : (fun x : Set.Icc (0 : ℝ) 1 ↦ f₀ x * f₁ x * (2 * x.1)) =
        fun x ↦ 4 * x.1 ^ 2 - 2 * x.1 := by ext x; simp [f₀, f₁]; ring
    rw [hfun, hint_P_eq (fun t ↦ 4 * t ^ 2 - 2 * t)]
    have hi := intervalIntegral_poly_zero_one
      (g := fun t : ℝ ↦ (4 / 3) * t ^ 3 - t ^ 2) (g' := fun t : ℝ ↦ 4 * t ^ 2 - 2 * t)
      (fun x _ ↦ (((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)).sub
        (hasDerivAt_pow 2 x)).congr_deriv (by ring))
      (by fun_prop)
    linarith
  have hu₁₀ : ⟪u₁, u₀⟫_ℝ = 1 / 3 := by rw [real_inner_comm, hu₀₁]
  have hu₁₁ : ⟪u₁, u₁⟫_ℝ = 1 / 3 := by
    rw [hinner_f f₁ f₁]
    have hfun : (fun x : Set.Icc (0 : ℝ) 1 ↦ f₁ x * f₁ x * (2 * x.1)) =
        fun x ↦ 8 * x.1 ^ 3 - 8 * x.1 ^ 2 + 2 * x.1 := by ext x; simp [f₁]; ring
    rw [hfun, hint_P_eq (fun t ↦ 8 * t ^ 3 - 8 * t ^ 2 + 2 * t)]
    have hi := intervalIntegral_poly_zero_one
      (g := fun t : ℝ ↦ 2 * t ^ 4 - (8 / 3) * t ^ 3 + t ^ 2)
      (g' := fun t : ℝ ↦ 8 * t ^ 3 - 8 * t ^ 2 + 2 * t)
      (fun x _ ↦ ((((hasDerivAt_pow 4 x).const_mul (2 : ℝ)).sub
        ((hasDerivAt_pow 3 x).const_mul (8 / 3 : ℝ))).add
          (hasDerivAt_pow 2 x)).congr_deriv (by ring))
      (by fun_prop)
    linarith
  have hTρ_apply (g : Lp ℝ 2 ρ) : T_ρ g = ⟪u₀, g⟫_ℝ • u₀ + ⟪u₁, g⟫_ℝ • u₁ := by
    refine Lp.ext ?_
    have hcoeff (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
        ⟪h.toLp 2 ρ ℝ, g⟫_ℝ = ∫ y, h y * g y ∂ρ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h.coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ)] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM (K.toLp 2 (ρ.prod ρ) ℝ) g,
      Lp.coeFn_add (⟪u₀, g⟫_ℝ • u₀) (⟪u₁, g⟫_ℝ • u₁),
      Lp.coeFn_smul ⟪u₀, g⟫_ℝ u₀, Lp.coeFn_smul ⟪u₁, g⟫_ℝ u₁,
      f₀.coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ),
      f₁.coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ),
      Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := ρ.prod ρ) (𝕜 := ℝ))]
      with x hTx hadd hs0 hs1 hf0 hf1 hKx
    rw [hTx, hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hf0, hf1,
      smul_eq_mul, smul_eq_mul]
    have hintK : ∫ y, (K.toLp 2 (ρ.prod ρ) ℝ) (x, y) * g y ∂ρ = ∫ y, K (x, y) * g y ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hKx] with y hy; rw [hy]
    rw [hintK]
    have hK_split : (fun y : Set.Icc (0 : ℝ) 1 ↦ K (x, y) * g y) =
        fun y ↦ f₀ x * (f₀ y * g y) + f₁ x * (f₁ y * g y) := by
      ext y; simp only [K, f₀, f₁, ContinuousMap.coe_mk, ContinuousMap.const_apply]; ring
    have hint0 : Integrable (fun y ↦ f₀ y * g y) ρ :=
      memLp_one_iff_integrable.1 ((f₀.memLp (p := 2) (μ := ρ) ℝ).mul (Lp.memLp g))
    have hint1 : Integrable (fun y ↦ f₁ y * g y) ρ :=
      memLp_one_iff_integrable.1 ((f₁.memLp (p := 2) (μ := ρ) ℝ).mul (Lp.memLp g))
    rw [hK_split, integral_add (hint0.const_mul _) (hint1.const_mul _),
      integral_const_mul, integral_const_mul, ← hcoeff f₀, ← hcoeff f₁]
    dsimp only [u₀, u₁]; ring
  have hrank_le : (T_ρ : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℝ 2 ρ).rank ≤ 2 := by
    have hle : LinearMap.range (T_ρ : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℝ 2 ρ) ≤
        Submodule.span ℝ ({u₀, u₁} : Set (Lp ℝ 2 ρ)) := by
      rintro _ ⟨g, rfl⟩
      change T_ρ g ∈ Submodule.span ℝ ({u₀, u₁} : Set (Lp ℝ 2 ρ))
      rw [hTρ_apply g]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hcard : Cardinal.mk ({u₀, u₁} : Set (Lp ℝ 2 ρ)) ≤ 2 :=
      (Cardinal.mk_insert_le).trans (by rw [Cardinal.mk_singleton]; norm_num)
    exact (Submodule.rank_mono hle).trans ((rank_span_le _).trans hcard) |>.trans_eq (by simp)
  have hsing2 : (T_ρ.singularValue 2 : ℝ) = 0 := by
    rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le hrank_le]; simp
  have hlin_u : LinearIndependent ℝ ![u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_u : ∑ j : Fin 2, c j • ![u₀, u₁] j = c 0 • u₀ + c 1 • u₁ := by
      simp [Fin.sum_univ_two]
    have hL2 : (c 0 • f₀ + c 1 • f₁).toLp 2 ρ ℝ = 0 := by
      refine (Lp.ext ?_).trans (hsum_u.symm.trans hc)
      filter_upwards [(c 0 • f₀ + c 1 • f₁).coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ),
        Lp.coeFn_add (c 0 • u₀) (c 1 • u₁), Lp.coeFn_smul (c 0) u₀, Lp.coeFn_smul (c 1) u₁,
        f₀.coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ), f₁.coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ)]
        with x hsum hadd hs0 hs1 hf0 hf1
      dsimp only [u₀, u₁] at hs0 hs1 ⊢
      rw [hsum, hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hf0, hf1]
      simp [smul_eq_mul]
    have hae : (fun x : Set.Icc (0 : ℝ) 1 ↦ c 0 * f₀ x + c 1 * f₁ x) =ᵐ[ρ] 0 := by
      filter_upwards [(c 0 • f₀ + c 1 • f₁).coeFn_toLp (p := 2) (μ := ρ) (𝕜 := ℝ),
        Lp.coeFn_zero ℝ 2 ρ] with x hx hz
      have h0 := congrArg (fun fn : Lp ℝ 2 ρ ↦ fn x) hL2
      rw [hx, hz, Pi.zero_apply] at h0
      simpa [smul_eq_mul] using h0
    have hae_P : ∀ᵐ x ∂P, 2 * x.1 = 0 ∨ c 0 + c 1 * (2 * x.1 - 1) = 0 := by
      have hae_wd : ∀ᵐ x ∂(P.withDensity fun x ↦ ENNReal.ofReal (2 * x.1)),
          c 0 * f₀ x + c 1 * f₁ x = 0 := hae
      rw [ae_withDensity_iff h2x_meas] at hae_wd
      filter_upwards [hae_wd] with x hx
      by_cases hx0 : 2 * x.1 = 0
      · exact Or.inl hx0
      · right
        have hx_pos : 0 < 2 * x.1 := lt_of_le_of_ne (mul_nonneg two_pos.le x.2.1) (Ne.symm hx0)
        simpa [f₀, f₁] using hx (ENNReal.ofReal_pos.2 hx_pos).ne'
    have hex_on (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
        ∃ x ∈ Set.Icc a b, c 0 + c 1 * (2 * x - 1) = 0 := by
      have hpos_m : 0 < P {x : Set.Icc (0 : ℝ) 1 | a ≤ x.1 ∧ x.1 ≤ b} := by
        rw [comap_subtype_coe_apply measurableSet_Icc]
        have hsub : Set.Ioo a b ⊆
            Subtype.val '' {x : Set.Icc (0 : ℝ) 1 | a ≤ x.1 ∧ x.1 ≤ b} := fun t ht ↦
          ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ⟨ht.1.le, ht.2.le⟩, rfl⟩
        exact (Real.volume_Ioo ▸ by simp [hab] : 0 < volume (Set.Ioo a b)).trans_le
          (measure_mono hsub)
      have hnot : ∃ x : Set.Icc (0 : ℝ) 1, (a ≤ x.1 ∧ x.1 ≤ b) ∧
          (2 * x.1 = 0 ∨ c 0 + c 1 * (2 * x.1 - 1) = 0) := by
        by_contra hnone; push Not at hnone
        exact hpos_m.ne' (measure_mono_null
          (fun x hx ↦ by simpa only [Set.mem_ofPred_eq, not_or] using hnone x hx)
          (ae_iff.1 hae_P))
      obtain ⟨x, hxab, hx_or⟩ := hnot
      exact ⟨x.1, hxab, hx_or.resolve_left (by linarith [hxab.1])⟩
    obtain ⟨x, hx, hx0⟩ := hex_on (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨y, hy, hy0⟩ := hex_on (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
    have hc1 : c 1 = 0 := by nlinarith [hx.2, hy.1]
    have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at hx0; exact hx0
    fin_cases i <;> simp [hc0, hc1]
  let W : Submodule ℝ (Lp ℝ 2 ρ) := Submodule.span ℝ (Set.range ![u₀, u₁])
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hW_rank : (1 : Cardinal) < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hlin_u, Fintype.card_fin]
    norm_num
  have hcoer (g : Lp ℝ 2 ρ) (hg : g ∈ W) : (1 / 10 : ℝ) * ‖g‖ ≤ ‖T_ρ g‖ := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hg
    obtain ⟨c, rfl⟩ := hg
    set c₀ := c 0; set c₁ := c 1
    have hsum_c : ∑ i : Fin 2, c i • ![u₀, u₁] i = c₀ • u₀ + c₁ • u₁ := by
      simp [Fin.sum_univ_two, c₀, c₁]
    rw [hsum_c]
    set g := c₀ • u₀ + c₁ • u₁
    have hnorm_g : ‖g‖ ^ 2 = c₀ ^ 2 + (2 / 3 : ℝ) * c₀ * c₁ + (1 / 3 : ℝ) * c₁ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [g]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hu₀₀, hu₀₁, hu₁₀, hu₁₁]
      ring
    have hu₀g : ⟪u₀, g⟫_ℝ = c₀ + (1 / 3 : ℝ) * c₁ := by
      dsimp only [g]; rw [inner_add_right, inner_smul_right, inner_smul_right, hu₀₀, hu₀₁]; ring
    have hu₁g : ⟪u₁, g⟫_ℝ = (1 / 3 : ℝ) * c₀ + (1 / 3 : ℝ) * c₁ := by
      dsimp only [g]; rw [inner_add_right, inner_smul_right, inner_smul_right, hu₁₀, hu₁₁]; ring
    have hquad_g : ⟪g, T_ρ g⟫_ℝ = ⟪u₀, g⟫_ℝ ^ 2 + ⟪u₁, g⟫_ℝ ^ 2 := by
      rw [hTρ_apply g, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm g u₀, real_inner_comm g u₁]; ring
    have hquad_le : (1 / 10 : ℝ) * ‖g‖ ^ 2 ≤ ⟪g, T_ρ g⟫_ℝ := by
      rw [hnorm_g, hquad_g, hu₀g, hu₁g, ← sub_nonneg]
      have hid : (c₀ + (1 / 3 : ℝ) * c₁) ^ 2 + ((1 / 3 : ℝ) * c₀ + (1 / 3 : ℝ) * c₁) ^ 2 -
          (1 / 10 : ℝ) * (c₀ ^ 2 + (2 / 3 : ℝ) * c₀ * c₁ + (1 / 3 : ℝ) * c₁ ^ 2) =
          ((91 * c₀ + 37 * c₁) ^ 2 + 178 * c₁ ^ 2) / 8190 := by ring
      rw [hid]; positivity
    rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hg_pos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · have hcs : ⟪g, T_ρ g⟫_ℝ ≤ ‖g‖ * ‖T_ρ g‖ := real_inner_le_norm g (T_ρ g)
      have hmul : ((1 / 10 : ℝ) * ‖g‖) * ‖g‖ ≤ ‖T_ρ g‖ * ‖g‖ := by linarith
      exact le_of_mul_le_mul_right hmul hg_pos
  have hsing1_pos : 0 < (T_ρ.singularValue 1 : ℝ) := by
    have hle := ContinuousLinearMap.le_singularValue_of_lt_rank T_ρ hW_rank hcoer
    linarith
  have htr_43 : ∑' j : ℕ, (T_ρ.singularValue j : ℝ) = 4 / 3 := by
    have hdiag : ∫ x, K (x, x) ∂ρ = ∫ x, K (x, x) * (2 * x.1) ∂P :=
      hint_ρ_eq ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩
    rw [tsum_singularValue_hilbertSchmidtIntegralCLM_eq hK_psd, hdiag]
    have hfun : (fun x : Set.Icc (0 : ℝ) 1 ↦ K (x, x) * (2 * x.1)) =
        fun x ↦ 8 * x.1 ^ 3 - 8 * x.1 ^ 2 + 4 * x.1 := by ext x; simp [K]; ring
    rw [hfun, hint_P_eq (fun t ↦ 8 * t ^ 3 - 8 * t ^ 2 + 4 * t)]
    have hi := intervalIntegral_poly_zero_one
      (g := fun t : ℝ ↦ 2 * t ^ 4 - (8 / 3) * t ^ 3 + 2 * t ^ 2)
      (g' := fun t : ℝ ↦ 8 * t ^ 3 - 8 * t ^ 2 + 4 * t)
      (fun x _ ↦ ((((hasDerivAt_pow 4 x).const_mul (2 : ℝ)).sub
        ((hasDerivAt_pow 3 x).const_mul (8 / 3 : ℝ))).add
          ((hasDerivAt_pow 2 x).const_mul (2 : ℝ))).congr_deriv (by ring))
      (by fun_prop)
    linarith
  have hgram_id :
      normalizedGramMatrix K ![⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [normalizedGramMatrix_apply, K]
  have htail_le :
      ∫ x : Fin 2 → Set.Icc (0 : ℝ) 1,
          ((normalizedGramMatrix_posSemidef K hK_psd x).isHermitian.eigenvalues₀ ⟨1, by decide⟩)
        ∂(Measure.pi fun _ : Fin 2 ↦ ρ) ≤
        (T_ρ.singularValue 1 : ℝ) := by
    have hfilt : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin 2)) ↦ 1 ≤ j.1)) =
        {⟨1, by decide⟩} := by
      ext j; fin_cases j <;> simp
    have hst := integral_sum_tail_eigenvalues₀_normalizedGramMatrix_le (ρ := ρ) hK_psd 2 1
    simp only [hfilt, Finset.sum_singleton] at hst
    refine hst.trans_eq ?_
    have htail_eq (j : ℕ) (hj : j ≠ 0) : (T_ρ.singularValue (1 + j) : ℝ) = 0 := by
      have h2le : 2 ≤ 1 + j := by omega
      have hle : (T_ρ.singularValue (1 + j) : ℝ) ≤ (T_ρ.singularValue 2 : ℝ) :=
        T_ρ.antitone_singularValue h2le
      linarith [NNReal.coe_nonneg (T_ρ.singularValue (1 + j)), hsing2]
    rw [tsum_eq_single 0 htail_eq, add_zero]
  exact ⟨hP_prob, hρ_prob, hK_psd, hρP, hrn, hsing1_pos, hsing2, htr_43, hgram_id, htail_le⟩

end Witness

end MeasureTheory
