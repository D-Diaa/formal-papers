module

public import PaperLib.Statistics.Causal.ResidualWeakLaws

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eicker–Huber–White Variance Consistency for Causal Regression Adjustment

Asymptotic consistency and conservative variance estimation of the Eicker–Huber–White (HC0)
sandwich standard errors for the Neyman, Fisher (additive), and Lin (fully interacted) OLS
treatment-effect estimators under completely randomized experiments (CRE) and standard Lean axioms.

All declarations are universe-polymorphic over filter indices `ι`, finite populations `U k`, and
finite covariate indices `J` (including empty `J`).

## Main declarations

- `ProbabilityTheory.tendstoInProb_neymanEhwVar`,
  `ProbabilityTheory.tendstoInProb_neymanEhwStdError_sq`,
  `ProbabilityTheory.tendstoInProb_fisherEhwVar`,
  `ProbabilityTheory.tendstoInProb_fisherEhwStdError_sq`,
  `ProbabilityTheory.tendstoInProb_linEhwVar`,
  `ProbabilityTheory.tendstoInProb_linEhwStdError_sq`: Eicker–Huber–White HC0 variance and squared
  standard-error consistency `N * se_md^2 - v_md →ₚ S_{τ, md}^2` for Neyman, Fisher, and Lin.
- `ProbabilityTheory.exists_regressionAdjustmentEHW_witness`: unconditional non-vacuity witness on
  `Fin (4 * (k + 2))` with `J = Fin 2`, `0 < S_{τ, N}^2`, `0 ≤ S_{τ, L}^2`, and all three HC0
  standard-error limits verified.
-/

public section

open Filter Finset MeasureTheory Matrix Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace ProbabilityTheory

/-! ### 1. Eicker–Huber–White (HC0) Variance and Standard-Error Consistency -/

section EhwConsistency

private lemma subCov_observedOutcome_treated'' {U : Type*} [DecidableEq U]
    (S : Finset U) (u Y₀ Y₁ : U → ℝ) :
    subCov S u (observedOutcome S Y₀ Y₁) = subCov S u Y₁ := by
  have hm : subMean S (observedOutcome S Y₀ Y₁) = subMean S Y₁ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_mem Y₀ Y₁ hi
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by rw [observedOutcome_of_mem Y₀ Y₁ hi]

private lemma subCov_observedOutcome_control'' {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (u Y₀ Y₁ : U → ℝ) :
    subCov Sᶜ u (observedOutcome S Y₀ Y₁) = subCov Sᶜ u Y₀ := by
  have hm : subMean Sᶜ (observedOutcome S Y₀ Y₁) = subMean Sᶜ Y₀ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)]

private lemma subCov_observedOutcome_self_treated' {U : Type*} [DecidableEq U]
    (S : Finset U) (Y₀ Y₁ : U → ℝ) :
    subCov S (observedOutcome S Y₀ Y₁) (observedOutcome S Y₀ Y₁) = subCov S Y₁ Y₁ := by
  have hm : subMean S (observedOutcome S Y₀ Y₁) = subMean S Y₁ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_mem Y₀ Y₁ hi
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by rw [observedOutcome_of_mem Y₀ Y₁ hi]

private lemma subCov_observedOutcome_self_control' {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (Y₀ Y₁ : U → ℝ) :
    subCov Sᶜ (observedOutcome S Y₀ Y₁) (observedOutcome S Y₀ Y₁) = subCov Sᶜ Y₀ Y₀ := by
  have hm : subMean Sᶜ (observedOutcome S Y₀ Y₁) = subMean Sᶜ Y₀ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)]

private lemma eventually_finPopMean_coord_pow_four_le'' {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {x : (k : ι) → U k → (J → ℝ)}
    {l : Filter ι} {u₀ : ℝ}
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ u₀) (j : J) :
    ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ u₀ := by
  refine hx4.mono fun k hk ↦ ?_
  have h1 : finPopMean (fun i ↦ x k i j ^ 4) ≤ finPopMean (fun i ↦ ∑ m : J, x k i m ^ 4) := by
    simp only [finPopMean_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact Finset.single_le_sum (f := fun m ↦ x k i m ^ 4)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  exact h1.trans hk

private lemma tendsto_arm_sizes_of_ratio'' {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {n : ι → ℕ} {l : Filter ι} {e₁ : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁)) :
    Tendsto (fun k ↦ (n k : ℝ)) l atTop ∧
      Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ))
        l (𝓝 (1 - e₁)) ∧
      Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop := by
  have h1 : Tendsto (fun k ↦ (n k : ℝ)) l atTop :=
    (he₁.pos_mul_atTop he₁0 hN).congr' <|
      (hN.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hk ↦ div_mul_cancel₀ _ hk.ne'
  have h2 : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ))
      l (𝓝 (1 - e₁)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub he₁).congr fun k ↦ by
      have hb_ne : (Fintype.card (U k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hnN k; omega)
      rw [Nat.cast_sub (hnN k).le]; field_simp [hb_ne]
  have h3 : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop :=
    (h2.pos_mul_atTop (sub_pos.mpr he₁1) hN).congr' <|
      (hN.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hk ↦ div_mul_cancel₀ _ hk.ne'
  exact ⟨h1, h2, h3⟩

private lemma continuous_mulVec_prod' {J : Type*} [Fintype J] :
    Continuous (fun p : Matrix J J ℝ × (J → ℝ) ↦ p.1 *ᵥ p.2) :=
  continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun m _ ↦
    ((continuous_apply m).comp ((continuous_apply j).comp continuous_fst)).mul
      ((continuous_apply m).comp continuous_snd)

private lemma tendstoInProb_subVecCov_self_treated {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov S (x k) (x k)) l S_xx := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  refine tendstoInProb_matrix_iff.mpr fun j m ↦ ?_
  simpa only [subVecCov_apply] using
    tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1 hnN hN hn_atTop
      (by simpa only [finPopVecVar_apply, finPopVecCov_apply] using hS_xx j m) (hx4 j) (hx4 m)

private lemma tendstoInProb_subVecCov_self_control {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {S_xx : Matrix J J ℝ} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov Sᶜ (x k) (x k)) l S_xx := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  refine tendstoInProb_matrix_iff.mpr fun j m ↦ ?_
  simpa only [subVecCov_apply] using
    tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
      (by simpa only [finPopVecVar_apply, finPopVecCov_apply] using hS_xx j m) (hx4 j) (hx4 m)

private lemma tendstoInProb_subVecMean_sub_finPopVecMean_treated {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) l atTop)
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecMean S (x k) - finPopVecMean (x k)) l 0 := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  refine tendstoInProb_pi_iff.mpr fun j ↦ ?_
  have hvar : ∀ᶠ k in l, finPopVar (fun i ↦ x k i j) ≤ 2 * (1 + max C 0) := by
    filter_upwards [hN.eventually (eventually_ge_atTop (2 : ℝ)), hx4 j] with k hkN hkx
    exact finPopVar_le_of_fourth_moment_bdd (by exact_mod_cast hkN) _ hkx
  simpa only [Pi.sub_apply, Pi.zero_apply, subVecMean_apply, finPopVecMean_apply] using
    tendstoInProb_subMean_sub_finPopMean hn1 hnN hN hn_atTop hvar

private lemma tendstoInProb_subVecMean_sub_finPopVecMean_control {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {l : Filter ι} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (hNn_atTop : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop)
    (hx4 : ∀ j, ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecMean Sᶜ (x k) - finPopVecMean (x k)) l 0 := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  refine tendstoInProb_pi_iff.mpr fun j ↦ ?_
  have hvar : ∀ᶠ k in l, finPopVar (fun i ↦ x k i j) ≤ 2 * (1 + max C 0) := by
    filter_upwards [hN.eventually (eventually_ge_atTop (2 : ℝ)), hx4 j] with k hkN hkx
    exact finPopVar_le_of_fourth_moment_bdd (by exact_mod_cast hkN) _ hkx
  simpa only [Pi.sub_apply, Pi.zero_apply, subVecMean_apply, finPopVecMean_apply] using
    tendstoInProb_subMean_compl_sub_finPopMean hnN hN hNn_atTop hvar

/-- **Neyman HC0 variance consistency under CRE**:
`(Fintype.card (U k) : ℝ) * neymanEhwVar S (observedOutcome S (Y₀ k) (Y₁ k)) -
  limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10 →ₚ limTauVar S_Y00 S_Y11 S_Y10`. -/
theorem tendstoInProb_neymanEhwVar {ι : Type*}
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {Y₀ Y₁ : (k : ι) → U k → ℝ} {l : Filter ι}
    {e₁ S_Y00 S_Y11 S_Y10 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ (Fintype.card (U k) : ℝ) *
        neymanEhwVar S (observedOutcome S (Y₀ k) (Y₁ k)) -
        limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10)
      l (limTauVar S_Y00 S_Y11 S_Y10) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, hcompl_ratio, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio'' hnN hN he₁0 he₁1 he₁
  have he₀_pos : 0 < 1 - e₁ := sub_pos.mpr he₁1
  have hw1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k (_ : Finset (U k)) ↦ (Fintype.card (U k) : ℝ) / (n k : ℝ)) l e₁⁻¹ := by
    refine tendstoInProb_of_tendsto _ ?_
    simpa only [one_div, inv_div] using he₁.inv₀ he₁0.ne'
  have hw0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k (_ : Finset (U k)) ↦
        (Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) l (1 - e₁)⁻¹ := by
    refine tendstoInProb_of_tendsto _ ?_
    simpa only [one_div, inv_div] using hcompl_ratio.inv₀ he₀_pos.ne'
  have hv1 := tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1
    (fun k ↦ (hnN k).le) hN hn_atTop (by simpa only [finPopVar_apply] using hS_Y11) hY1_4 hY1_4
  have hv0 := tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
    (by simpa only [finPopVar_apply] using hS_Y00) hY0_4 hY0_4
  have hsum : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subCov S (Y₁ k) (Y₁ k) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
          subCov Sᶜ (Y₀ k) (Y₀ k) -
        limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10)
      l (limTauVar S_Y00 S_Y11 S_Y10) := by
    have hlim_eq : e₁⁻¹ * S_Y11 + (1 - e₁)⁻¹ * S_Y00 -
        limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10 = limTauVar S_Y00 S_Y11 S_Y10 := by
      simp only [limCreVarNeyman_apply, creAsyVar_apply]; ring
    simpa only [hlim_eq] using ((hw1.mul hv1).add (hw0.mul hv0)).sub
      (tendstoInProb_const _ l (limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10))
  refine hsum.congr_ae (Eventually.of_forall fun k ↦ ?_)
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hn1 k)
  have hSc : Sᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, hcard]
    have hlt := hnN k
    omega)
  rw [neymanEhwVar_eq hS hSc (observedOutcome S (Y₀ k) (Y₁ k)),
    subCov_observedOutcome_self_treated', subCov_observedOutcome_self_control',
    Finset.card_compl, hcard]
  ring

/-- **Neyman HC0 squared standard-error consistency under CRE**:
`(Fintype.card (U k) : ℝ) * neymanEhwStdError S (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
  limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10 →ₚ limTauVar S_Y00 S_Y11 S_Y10`. -/
theorem tendstoInProb_neymanEhwStdError_sq {ι : Type*}
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {Y₀ Y₁ : (k : ι) → U k → ℝ} {l : Filter ι}
    {e₁ S_Y00 S_Y11 S_Y10 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ (Fintype.card (U k) : ℝ) *
        neymanEhwStdError S (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
        limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10)
      l (limTauVar S_Y00 S_Y11 S_Y10) := by
  refine (tendstoInProb_neymanEhwVar hn1 hnN hN he₁0 he₁1 he₁ hS_Y00 hS_Y11
    hY0_4 hY1_4 (S_Y10 := S_Y10)).congr_ae
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦ ?_)
  dsimp only
  rw [neymanEhwStdError_apply, ehwStdError_sq, neymanEhwVar_apply]

/-- **Fisher additive-adjustment HC0 variance consistency under CRE**:
`(Fintype.card (U k) : ℝ) * fisherEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) -
  limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 →ₚ
  limTauVar S_Y00 S_Y11 S_Y10`. -/
theorem tendstoInProb_fisherEhwVar {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ}
    {S_Y00 S_Y11 S_Y10 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ (Fintype.card (U k) : ℝ) *
        fisherEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) -
        limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      l (limTauVar S_Y00 S_Y11 S_Y10) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, hcompl_ratio, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio'' hnN hN he₁0 he₁1 he₁
  have he₀_pos : 0 < 1 - e₁ := sub_pos.mpr he₁1
  have hx4_j := eventually_finPopMean_coord_pow_four_le'' hx4
  set γF : J → ℝ := limFisherSlope (1 - e₁) e₁ S_xx S_xY0 S_xY1
  let γHatF : (k : ι) → Finset (U k) → (J → ℝ) :=
    fun k S ↦ fisherSampleSlope S (x k) (observedOutcome S (Y₀ k) (Y₁ k))
  let vHat : (k : ι) → Finset (U k) → (J → ℝ) :=
    fun k S ↦ (pooledSubVecCov S (x k))⁻¹ *ᵥ (subVecMean S (x k) - subVecMean Sᶜ (x k))
  have hγF : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHatF l γF :=
    tendstoInProb_fisherSampleSlope hn1 hnN hN he₁0 he₁1 he₁ hS_xx_pos
      hS_xx hS_xY0 hS_xY1 hx4_j hY0_4 hY1_4
  have hvHat : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) vHat l 0 := by
    have hinv := tendstoInProb_inv_of_posDef hS_xx_pos
      (tendstoInProb_pooledSubVecCov hn1 hnN hN he₁0 he₁1 he₁ hS_xx hx4_j)
    have hdiff := (tendstoInProb_subVecMean_sub_finPopVecMean_treated hn1 (fun k ↦ (hnN k).le)
      hN hn_atTop hx4_j).sub
      (tendstoInProb_subVecMean_sub_finPopVecMean_control hnN hN hNn_atTop hx4_j)
    have hdiff0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
        (fun k S ↦ subVecMean S (x k) - subVecMean Sᶜ (x k)) l 0 := by
      have h0 : (0 : J → ℝ) - (0 : J → ℝ) = 0 := sub_zero _
      rw [← h0]
      exact hdiff.congr_ae (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦
        sub_sub_sub_cancel_right (subVecMean S (x k)) (subVecMean Sᶜ (x k)) (finPopVecMean (x k)))
    simpa [vHat, Matrix.mulVec_zero] using
      (hinv.prodMk hdiff0).continuous_comp continuous_mulVec_prod'.continuousAt
  have hr1 := tendstoInProb_subMean_sq_armLinResidual_treated hn1 hnN hN he₁0 he₁1 he₁
    hS_xx hS_xY1 hS_Y11 hx4 hY1_4 hγF (Y₀ := Y₀)
  have hr0 := tendstoInProb_subMean_sq_armLinResidual_control hn1 hnN hN he₁0 he₁1 he₁
    hS_xx hS_xY0 hS_Y00 hx4 hY0_4 hγF (Y₁ := Y₁)
  have hc1 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_treated hn1 hnN hN he₁0 he₁1
    he₁ hS_xx hS_xY1 hS_Y11 hx4 hY1_4 hγF hvHat (Y₀ := Y₀)
  have hc0 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_control hn1 hnN hN he₁0 he₁1
    he₁ hS_xx hS_xY0 hS_Y00 hx4 hY0_4 hγF hvHat (Y₁ := Y₁)
  have hq1 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_treated hn1
    (fun k ↦ (hnN k).le) hx4 hY1_4 hγF hvHat (Y₀ := Y₀)
  have hq0 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_control hnN
    hx4 hY0_4 hγF hvHat (Y₁ := Y₁)
  have hw1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k (_ : Finset (U k)) ↦ (Fintype.card (U k) : ℝ) / (n k : ℝ)) l e₁⁻¹ :=
    tendstoInProb_of_tendsto _ (by simpa only [one_div, inv_div] using he₁.inv₀ he₁0.ne')
  have hw0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k (_ : Finset (U k)) ↦
        (Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) l (1 - e₁)⁻¹ :=
    tendstoInProb_of_tendsto _
      (by simpa only [one_div, inv_div] using hcompl_ratio.inv₀ he₀_pos.ne')
  have hp1 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) he₁
  have hp0 := tendstoInProb_of_tendsto (fun k ↦ uniformSubsetMeasure (U k) (n k)) hcompl_ratio
  have hcomb : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) -
        2 * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) +
        2 * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) +
        ((n k : ℝ) / (Fintype.card (U k) : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) +
        (((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) -
        limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      l (limTauVar S_Y00 S_Y11 S_Y10) := by
    have hlim_eq : e₁⁻¹ * limAdjustedVar S_xx S_xY1 S_Y11 γF +
        (1 - e₁)⁻¹ * limAdjustedVar S_xx S_xY0 S_Y00 γF - 2 * 0 + 2 * 0 + e₁ * 0 + (1 - e₁) * 0 -
        limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 =
        limTauVar S_Y00 S_Y11 S_Y10 := by
      simp only [limCreVarFisher_apply, creAsyVar_apply, γF]; ring
    simpa only [hlim_eq] using
      ((((((hw1.mul hr1).add (hw0.mul hr0)).sub ((tendstoInProb_const _ l (2 : ℝ)).mul hc1)).add
        ((tendstoInProb_const _ l (2 : ℝ)).mul hc0)).add (hp1.mul hq1)).add (hp0.mul hq0)).sub
        (tendstoInProb_const _ l
          (limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10))
  have hbad : Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ IsUnit (pooledSubVecCov S (x k)).det}) l (𝓝 0) :=
    tendsto_measureReal_not_isUnit_det_pooledSubVecCov hn1 hnN hN he₁0 he₁1 he₁
      hS_xx_pos hS_xx hx4_j
  refine tendstoInProb_iff.mpr fun ε hε ↦ ?_
  have hlim_zero : Tendsto (fun k ↦
      (uniformSubsetMeasure (U k) (n k)).real {S : Finset (U k) | ε ≤ dist (
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) -
        2 * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) +
        2 * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) +
        ((n k : ℝ) / (Fintype.card (U k) : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) +
        (((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) -
        limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        (limTauVar S_Y00 S_Y11 S_Y10)} +
      (uniformSubsetMeasure (U k) (n k)).real
        {S : Finset (U k) | ¬ IsUnit (pooledSubVecCov S (x k)).det}) l (𝓝 0) := by
    simpa only [add_zero] using (tendstoInProb_iff.mp hcomb ε hε).add hbad
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hlim_zero
  have hsub : {S : Finset (U k) | ε ≤ dist ((Fintype.card (U k) : ℝ) *
        fisherEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) -
        limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        (limTauVar S_Y00 S_Y11 S_Y10)} ⊆
      {S : Finset (U k) | ε ≤ dist (
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) -
        2 * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) +
        2 * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) +
        ((n k : ℝ) / (Fintype.card (U k) : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) +
        (((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) -
        limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        (limTauVar S_Y00 S_Y11 S_Y10)} ∪
      {S : Finset (U k) | ¬ IsUnit (pooledSubVecCov S (x k)).det} ∪
      {S : Finset (U k) | S.card ≠ n k} := by
    intro S hS
    by_cases hdet : IsUnit (pooledSubVecCov S (x k)).det
    · by_cases hcard : S.card = n k
      · refine Or.inl (Or.inl ?_)
        have hSp : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hn1 k)
        have hSc : Sᶜ.Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_compl, hcard]; have := hnN k; omega)
        have hehw := fisherEhwVar_eq hSp hSc hdet (observedOutcome S (Y₀ k) (Y₁ k))
        have hres1 : ∀ i ∈ S,
            multipleOlsResidual (fisherDesign S (x k)) (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 =
            armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 :=
          fun i hi ↦ by
            rw [fisherResidual_eq_armLinResidual_mem hSp hSc hdet
              (observedOutcome S (Y₀ k) (Y₁ k)) hi]
        have hres0 : ∀ i ∈ Sᶜ,
            multipleOlsResidual (fisherDesign S (x k)) (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 =
            armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 :=
          fun i hi ↦ by
            rw [fisherResidual_eq_armLinResidual_notMem hSp hSc hdet
              (observedOutcome S (Y₀ k) (Y₁ k)) hi]
        have hm1 : subMean S (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) =
            subMean S (fun i ↦
              armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) := by
          simp only [subMean_apply]; congr 1; exact Finset.sum_congr rfl hres1
        have hm0 : subMean Sᶜ (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) =
            subMean Sᶜ (fun i ↦
              armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) := by
          simp only [subMean_apply]; congr 1; exact Finset.sum_congr rfl hres0
        have hc1' : subMean S (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) =
            subMean S (fun i ↦
              armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) := by
          simp only [subMean_apply]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hres1 i hi]
        have hc0' : subMean Sᶜ (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) =
            subMean Sᶜ (fun i ↦
              armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) := by
          simp only [subMean_apply]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hres0 i hi]
        have hq1' : subMean S (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) =
            subMean S (fun i ↦
              armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) := by
          simp only [subMean_apply]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hres1 i hi]
        have hq0' : subMean Sᶜ (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) =
            subMean Sᶜ (fun i ↦
              armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) := by
          simp only [subMean_apply]; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hres0 i hi]
        have hN_ne : (Fintype.card (U k) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := hnN k; omega)
        have hfull : (Fintype.card (U k) : ℝ) *
            fisherEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) =
            ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
              armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) +
            ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
              subMean Sᶜ (fun i ↦
                armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) -
            2 * subMean S (fun i ↦
              armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) +
            2 * subMean Sᶜ (fun i ↦
              armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) +
            ((n k : ℝ) / (Fintype.card (U k) : ℝ)) * subMean S (fun i ↦
              armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) +
            (((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ)) *
              subMean Sᶜ (fun i ↦
                armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
                  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) := by
          rw [hehw]
          change (Fintype.card (U k) : ℝ) *
            ((S.card : ℝ)⁻¹ * subMean S (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) +
            (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) -
            2 * (Fintype.card (U k) : ℝ)⁻¹ * subMean S (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) +
            2 * (Fintype.card (U k) : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) +
            ((S.card : ℝ) / (Fintype.card (U k) : ℝ) ^ 2) * subMean S (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) +
            ((Sᶜ.card : ℝ) / (Fintype.card (U k) : ℝ) ^ 2) * subMean Sᶜ (fun i ↦
              multipleOlsResidual (fisherDesign S (x k))
                (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2)) = _
          rw [hm1, hm0, hc1', hc0', hq1', hq0', Finset.card_compl, hcard]
          field_simp [hN_ne]
        rw [Set.mem_ofPred_eq] at hS ⊢
        rw [← hfull]
        exact hS
      · exact Or.inr hcard
    · exact Or.inl (Or.inr hdet)
  have hnull : (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | S.card ≠ n k} = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_card_eq_uniformSubsetMeasure (U := U k) (n := n k)),
      ENNReal.toReal_zero]
  have hmono1 := measureReal_mono (μ := uniformSubsetMeasure (U k) (n k)) hsub
  have hu1 := measureReal_union_le (μ := uniformSubsetMeasure (U k) (n k))
    ({S : Finset (U k) | ε ≤ dist (
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) -
      2 * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) +
      2 * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) +
      ((n k : ℝ) / (Fintype.card (U k) : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) +
      (((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ)) * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) -
      limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      (limTauVar S_Y00 S_Y11 S_Y10)} ∪
    {S : Finset (U k) | ¬ IsUnit (pooledSubVecCov S (x k)).det})
    {S : Finset (U k) | S.card ≠ n k}
  have hu2 := measureReal_union_le (μ := uniformSubsetMeasure (U k) (n k))
    {S : Finset (U k) | ε ≤ dist (
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2) -
      2 * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S)) +
      2 * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S)) +
      ((n k : ℝ) / (Fintype.card (U k) : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat k S) ^ 2) +
      (((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ)) * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHatF k S) i ^ 2 *
          ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat k S) ^ 2) -
      limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      (limTauVar S_Y00 S_Y11 S_Y10)}
    {S : Finset (U k) | ¬ IsUnit (pooledSubVecCov S (x k)).det}
  rw [hnull, add_zero] at hu1
  exact hmono1.trans (hu1.trans hu2)

/-- **Fisher additive-adjustment HC0 squared standard-error consistency under CRE**:
`(Fintype.card (U k) : ℝ) * fisherEhwStdError S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
  limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 →ₚ
  limTauVar S_Y00 S_Y11 S_Y10`. -/
theorem tendstoInProb_fisherEhwStdError_sq {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ}
    {S_Y00 S_Y11 S_Y10 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ (Fintype.card (U k) : ℝ) *
        fisherEhwStdError S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
        limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      l (limTauVar S_Y00 S_Y11 S_Y10) := by
  refine (tendstoInProb_fisherEhwVar hn1 hnN hN he₁0 he₁1 he₁ hS_xx_pos hS_xx hS_xY0 hS_xY1
    hS_Y00 hS_Y11 hx4 hY0_4 hY1_4 (S_Y10 := S_Y10)).congr_ae
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦ ?_)
  dsimp only
  rw [fisherEhwStdError_apply, ehwStdError_sq, fisherEhwVar_apply]

/-- **Lin fully interacted HC0 variance consistency under CRE**:
`(Fintype.card (U k) : ℝ) * linEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) -
  limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 →ₚ
  limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
    (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1)`. -/
theorem tendstoInProb_linEhwVar {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ}
    {S_Y00 S_Y11 S_Y10 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ (Fintype.card (U k) : ℝ) *
        linEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) -
        limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      l (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
          (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1)) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, hcompl_ratio, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio'' hnN hN he₁0 he₁1 he₁
  have he₀_pos : 0 < 1 - e₁ := sub_pos.mpr he₁1
  have hx4_j := eventually_finPopMean_coord_pow_four_le'' hx4
  set γ₁ : J → ℝ := limOlsSlope S_xx S_xY1
  set γ₀ : J → ℝ := limOlsSlope S_xx S_xY0
  let γHat₁ : (k : ι) → Finset (U k) → (J → ℝ) :=
    fun k S ↦ subOlsSlope S (x k) (observedOutcome S (Y₀ k) (Y₁ k))
  let γHat₀ : (k : ι) → Finset (U k) → (J → ℝ) :=
    fun k S ↦ subOlsSlope Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k))
  let vHat₁ : (k : ι) → Finset (U k) → (J → ℝ) :=
    fun k S ↦ (subVecCov S (x k) (x k))⁻¹ *ᵥ (subVecMean S (x k) - finPopVecMean (x k))
  let vHat₀ : (k : ι) → Finset (U k) → (J → ℝ) :=
    fun k S ↦ (subVecCov Sᶜ (x k) (x k))⁻¹ *ᵥ (subVecMean Sᶜ (x k) - finPopVecMean (x k))
  have hγ1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₁ l γ₁ :=
    (tendstoInProb_subOlsSlope_treated hn1 (fun k ↦ (hnN k).le) hN hn_atTop hS_xx_pos
      hS_xx hS_xY1 hx4_j hY1_4).congr_ae (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦
        by simp only [γHat₁, subOlsSlope_def, subCov_observedOutcome_treated''])
  have hγ0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₀ l γ₀ :=
    (tendstoInProb_subOlsSlope_control hnN hN hNn_atTop hS_xx_pos
      hS_xx hS_xY0 hx4_j hY0_4).congr_ae (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦
        by simp only [γHat₀, subOlsSlope_def, subCov_observedOutcome_control''])
  have hv1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) vHat₁ l 0 := by
    have hinv := tendstoInProb_inv_of_posDef hS_xx_pos
      (tendstoInProb_subVecCov_self_treated hn1 (fun k ↦ (hnN k).le) hN hn_atTop hS_xx hx4_j)
    have hmean := tendstoInProb_subVecMean_sub_finPopVecMean_treated hn1 (fun k ↦ (hnN k).le)
      hN hn_atTop hx4_j
    simpa [vHat₁, Matrix.mulVec_zero] using
      (hinv.prodMk hmean).continuous_comp continuous_mulVec_prod'.continuousAt
  have hv0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) vHat₀ l 0 := by
    have hinv := tendstoInProb_inv_of_posDef hS_xx_pos
      (tendstoInProb_subVecCov_self_control hnN hN hNn_atTop hS_xx hx4_j)
    have hmean := tendstoInProb_subVecMean_sub_finPopVecMean_control hnN hN hNn_atTop hx4_j
    simpa [vHat₀, Matrix.mulVec_zero] using
      (hinv.prodMk hmean).continuous_comp continuous_mulVec_prod'.continuousAt
  have hr1 := tendstoInProb_subMean_sq_armLinResidual_treated hn1 hnN hN he₁0 he₁1 he₁
    hS_xx hS_xY1 hS_Y11 hx4 hY1_4 hγ1 (Y₀ := Y₀)
  have hr0 := tendstoInProb_subMean_sq_armLinResidual_control hn1 hnN hN he₁0 he₁1 he₁
    hS_xx hS_xY0 hS_Y00 hx4 hY0_4 hγ0 (Y₁ := Y₁)
  have hc1 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_treated hn1 hnN hN he₁0 he₁1
    he₁ hS_xx hS_xY1 hS_Y11 hx4 hY1_4 hγ1 hv1 (Y₀ := Y₀)
  have hc0 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_control hn1 hnN hN he₁0 he₁1
    he₁ hS_xx hS_xY0 hS_Y00 hx4 hY0_4 hγ0 hv0 (Y₁ := Y₁)
  have hq1 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_treated hn1
    (fun k ↦ (hnN k).le) hx4 hY1_4 hγ1 hv1 (Y₀ := Y₀)
  have hq0 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_control hnN
    hx4 hY0_4 hγ0 hv0 (Y₁ := Y₁)
  have hw1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k (_ : Finset (U k)) ↦ (Fintype.card (U k) : ℝ) / (n k : ℝ)) l e₁⁻¹ :=
    tendstoInProb_of_tendsto _ (by simpa only [one_div, inv_div] using he₁.inv₀ he₁0.ne')
  have hw0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k (_ : Finset (U k)) ↦
        (Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) l (1 - e₁)⁻¹ :=
    tendstoInProb_of_tendsto _
      (by simpa only [one_div, inv_div] using hcompl_ratio.inv₀ he₀_pos.ne')
  have hcomb : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) -
        2 * ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
        2 * ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
          subMean Sᶜ (fun i ↦
            armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
              ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
          subMean Sᶜ (fun i ↦
            armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
              ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) -
        limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      l (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁) := by
    have hlim_eq : e₁⁻¹ * limAdjustedVar S_xx S_xY1 S_Y11 γ₁ +
        (1 - e₁)⁻¹ * limAdjustedVar S_xx S_xY0 S_Y00 γ₀ -
        2 * e₁⁻¹ * 0 - 2 * (1 - e₁)⁻¹ * 0 + e₁⁻¹ * 0 + (1 - e₁)⁻¹ * 0 -
        limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 =
        limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁ := by
      simp only [limCreVarLin_apply, creAsyVar_apply, γ₀, γ₁]; ring
    simpa only [hlim_eq] using
      ((((((hw1.mul hr1).add (hw0.mul hr0)).sub
        (((tendstoInProb_const _ l (2 : ℝ)).mul hw1).mul hc1)).sub
        (((tendstoInProb_const _ l (2 : ℝ)).mul hw0).mul hc0)).add
        (hw1.mul hq1)).add (hw0.mul hq0)).sub
        (tendstoInProb_const _ l (limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10))
  have hbad1 : Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det}) l (𝓝 0) :=
    tendsto_measureReal_not_isUnit_det_subVecCov hn1 (fun k ↦ (hnN k).le)
      hN hn_atTop hS_xx_pos hS_xx hx4_j
  have hbad0 : Tendsto (fun k ↦ (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | ¬ IsUnit (subVecCov Sᶜ (x k) (x k)).det}) l (𝓝 0) :=
    tendsto_measureReal_not_isUnit_det_subVecCov_compl hnN hN hNn_atTop
      hS_xx_pos hS_xx hx4_j
  refine tendstoInProb_iff.mpr fun ε hε ↦ ?_
  have hlim_zero : Tendsto (fun k ↦
      ((uniformSubsetMeasure (U k) (n k)).real {S : Finset (U k) | ε ≤ dist (
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) -
        2 * ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
        2 * ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
          subMean Sᶜ (fun i ↦
            armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
              ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
          subMean Sᶜ (fun i ↦
            armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
              ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) -
        limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁)} +
      (uniformSubsetMeasure (U k) (n k)).real
        {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det}) +
      (uniformSubsetMeasure (U k) (n k)).real
        {S : Finset (U k) | ¬ IsUnit (subVecCov Sᶜ (x k) (x k)).det}) l (𝓝 0) := by
    have ht := ((tendstoInProb_iff.mp hcomb ε hε).add hbad1).add hbad0
    simpa only [add_zero] using ht
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hlim_zero
  have hsub : {S : Finset (U k) | ε ≤ dist ((Fintype.card (U k) : ℝ) *
        linEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) -
        limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁)} ⊆
      ({S : Finset (U k) | ε ≤ dist (
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) -
        2 * ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
        2 * ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
          subMean Sᶜ (fun i ↦
            armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
              ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
        ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
        ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
          subMean Sᶜ (fun i ↦
            armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
              ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) -
        limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁)} ∪
      {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det} ∪
      {S : Finset (U k) | ¬ IsUnit (subVecCov Sᶜ (x k) (x k)).det}) ∪
      {S : Finset (U k) | S.card ≠ n k} := by
    intro S hS
    by_cases hdet1 : IsUnit (subVecCov S (x k) (x k)).det
    · by_cases hdet0 : IsUnit (subVecCov Sᶜ (x k) (x k)).det
      · by_cases hcard : S.card = n k
        · refine Or.inl (Or.inl (Or.inl ?_))
          have hSp : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hn1 k)
          have hSc : Sᶜ.Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_compl, hcard]; have := hnN k; omega)
          have hehw := linEhwVar_eq hSp hSc hdet1 hdet0 (observedOutcome S (Y₀ k) (Y₁ k))
          have hres1 : ∀ i ∈ S,
              multipleOlsResidual (linDesign S (x k)) (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 =
              armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 :=
            fun i hi ↦ by
              rw [linResidual_eq_armLinResidual_mem hSp hSc hdet1 hdet0
                (observedOutcome S (Y₀ k) (Y₁ k)) hi]
          have hres0 : ∀ i ∈ Sᶜ,
              multipleOlsResidual (linDesign S (x k)) (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 =
              armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 :=
            fun i hi ↦ by
              rw [linResidual_eq_armLinResidual_notMem hSp hSc hdet1 hdet0
                (observedOutcome S (Y₀ k) (Y₁ k)) hi]
          have hm1 : subMean S (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) =
              subMean S (fun i ↦
                armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) := by
            simp only [subMean_apply]; congr 1; exact Finset.sum_congr rfl hres1
          have hm0 : subMean Sᶜ (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) =
              subMean Sᶜ (fun i ↦
                armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) := by
            simp only [subMean_apply]; congr 1; exact Finset.sum_congr rfl hres0
          have hc1' : subMean S (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) =
              subMean S (fun i ↦
                armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) := by
            simp only [subMean_apply]; congr 1
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hres1 i hi]
          have hc0' : subMean Sᶜ (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) =
              subMean Sᶜ (fun i ↦
                armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
                  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) := by
            simp only [subMean_apply]; congr 1
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hres0 i hi]
          have hq1' : subMean S (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) =
              subMean S (fun i ↦
                armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) := by
            simp only [subMean_apply]; congr 1
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hres1 i hi]
          have hq0' : subMean Sᶜ (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) =
              subMean Sᶜ (fun i ↦
                armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
                  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) := by
            simp only [subMean_apply]; congr 1
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hres0 i hi]
          have hfull : (Fintype.card (U k) : ℝ) *
              linEhwVar S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) =
              ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
                armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) +
              ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
                subMean Sᶜ (fun i ↦
                  armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) -
              2 * ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
                armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
              2 * ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
                subMean Sᶜ (fun i ↦
                  armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
                    ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
              ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
                armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
              ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
                subMean Sᶜ (fun i ↦
                  armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
                    ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) := by
            rw [hehw]
            change (Fintype.card (U k) : ℝ) *
              ((S.card : ℝ)⁻¹ * subMean S (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) +
              (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2) -
              2 * (S.card : ℝ)⁻¹ * subMean S (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
              2 * (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
              (S.card : ℝ)⁻¹ * subMean S (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
              (Sᶜ.card : ℝ)⁻¹ * subMean Sᶜ (fun i ↦
                multipleOlsResidual (linDesign S (x k))
                  (observedOutcome S (Y₀ k) (Y₁ k)) i ^ 2 *
                  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2)) = _
            rw [hm1, hm0, hc1', hc0', hq1', hq0', Finset.card_compl, hcard]
            ring
          rw [Set.mem_ofPred_eq] at hS ⊢
          rw [← hfull]
          exact hS
        · exact Or.inr hcard
      · exact Or.inl (Or.inr hdet0)
    · exact Or.inl (Or.inl (Or.inr hdet1))
  have hnull : (uniformSubsetMeasure (U k) (n k)).real
      {S : Finset (U k) | S.card ≠ n k} = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_card_eq_uniformSubsetMeasure (U := U k) (n := n k)),
      ENNReal.toReal_zero]
  have hmono1 := measureReal_mono (μ := uniformSubsetMeasure (U k) (n k)) hsub
  have hu1 := measureReal_union_le (μ := uniformSubsetMeasure (U k) (n k))
    ({S : Finset (U k) | ε ≤ dist (
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) -
      2 * ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
      2 * ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) -
      limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁)} ∪
    {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det} ∪
    {S : Finset (U k) | ¬ IsUnit (subVecCov Sᶜ (x k) (x k)).det})
    {S : Finset (U k) | S.card ≠ n k}
  have hu2 := measureReal_union_le (μ := uniformSubsetMeasure (U k) (n k))
    ({S : Finset (U k) | ε ≤ dist (
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) -
      2 * ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
      2 * ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) -
      limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁)} ∪
    {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det})
    {S : Finset (U k) | ¬ IsUnit (subVecCov Sᶜ (x k) (x k)).det}
  have hu3 := measureReal_union_le (μ := uniformSubsetMeasure (U k) (n k))
    {S : Finset (U k) | ε ≤ dist (
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) * subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) -
      2 * ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) -
      2 * ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) +
      ((Fintype.card (U k) : ℝ) / (n k : ℝ)) * subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) +
      ((Fintype.card (U k) : ℝ) / ((Fintype.card (U k) - n k : ℕ) : ℝ)) *
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) -
      limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁)}
    {S : Finset (U k) | ¬ IsUnit (subVecCov S (x k) (x k)).det}
  rw [hnull, add_zero] at hu1
  exact hmono1.trans (hu1.trans (hu2.trans (add_le_add hu3 le_rfl)))

/-- **Lin fully interacted HC0 squared standard-error consistency under CRE**:
`(Fintype.card (U k) : ℝ) * linEhwStdError S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
  limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 →ₚ
  limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
    (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1)`. -/
theorem tendstoInProb_linEhwStdError_sq {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ}
    {S_Y00 S_Y11 S_Y10 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ (Fintype.card (U k) : ℝ) *
        linEhwStdError S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
        limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
      l (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
          (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1)) := by
  refine (tendstoInProb_linEhwVar hn1 hnN hN he₁0 he₁1 he₁ hS_xx_pos hS_xx hS_xY0 hS_xY1
    hS_Y00 hS_Y11 hx4 hY0_4 hY1_4 (S_Y10 := S_Y10)).congr_ae
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun S ↦ ?_)
  dsimp only
  rw [linEhwStdError_apply, ehwStdError_sq, linEhwVar_apply]

end EhwConsistency

/-! ### 2. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private lemma sum_fin_four_mul' {m : ℕ} (f : Fin 4 → ℝ) :
    ∑ i : Fin (4 * m), f (finProdFinEquiv.symm i).1 = (m : ℝ) * ∑ a : Fin 4, f a := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin 4 × Fin m ↦ f p.1) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]

/-- Concrete unconditional non-vacuity witness on `U k = Fin (4 * (k + 2))`, `n k = k + 2`
(`e₁ = 1 / 4`), and `J = Fin 2` realizing all Eicker–Huber–White HC0 consistency hypotheses
simultaneously with `S_xx.PosDef`, conservative biases `S_{τ, N}^2 = S_{τ, F}^2 = 5` and
`S_{τ, L}^2 = 0`, and convergence in probability of all three HC0 squared standard errors. -/
theorem exists_regressionAdjustmentEHW_witness :
    ∃ (x : (k : ℕ) → Fin (4 * (k + 2)) → (Fin 2 → ℝ))
      (Y₀ Y₁ : (k : ℕ) → Fin (4 * (k + 2)) → ℝ)
      (S_xx : Matrix (Fin 2) (Fin 2) ℝ) (S_xY0 S_xY1 : Fin 2 → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ)
      (_hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (4 * (k + 2)))),
      S_xx.PosDef ∧
      0 < limTauVar S_Y00 S_Y11 S_Y10 ∧
      0 ≤ limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
        (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1) ∧
      tendstoInProb (fun k ↦ uniformSubsetMeasure (Fin (4 * (k + 2))) (k + 2))
        (fun k S ↦ (Fintype.card (Fin (4 * (k + 2))) : ℝ) *
          neymanEhwStdError S (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
          limCreVarNeyman (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_Y00 S_Y11 S_Y10)
        atTop (limTauVar S_Y00 S_Y11 S_Y10) ∧
      tendstoInProb (fun k ↦ uniformSubsetMeasure (Fin (4 * (k + 2))) (k + 2))
        (fun k S ↦ (Fintype.card (Fin (4 * (k + 2))) : ℝ) *
          fisherEhwStdError S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
          limCreVarFisher (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        atTop (limTauVar S_Y00 S_Y11 S_Y10) ∧
      tendstoInProb (fun k ↦ uniformSubsetMeasure (Fin (4 * (k + 2))) (k + 2))
        (fun k S ↦ (Fintype.card (Fin (4 * (k + 2))) : ℝ) *
          linEhwStdError S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) ^ 2 -
          limCreVarLin (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)
        atTop (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
          (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1)) := by
  let w₀ : Fin 4 → ℝ := ![-1, -1, 1, 1]
  let w₁ : Fin 4 → ℝ := ![-1, 1, -1, 1]
  let w₂ : Fin 4 → ℝ := ![1, -1, -1, 1]
  let y₀ : Fin 4 → ℝ := fun a ↦ 2 * w₀ a + w₂ a
  let y₁ : Fin 4 → ℝ := fun a ↦ w₁ a + w₂ a
  let x : (k : ℕ) → Fin (4 * (k + 2)) → (Fin 2 → ℝ) :=
    fun _ i j ↦ if j = 0 then w₀ (finProdFinEquiv.symm i).1 else w₁ (finProdFinEquiv.symm i).1
  let Y₀ : (k : ℕ) → Fin (4 * (k + 2)) → ℝ := fun _ i ↦ y₀ (finProdFinEquiv.symm i).1
  let Y₁ : (k : ℕ) → Fin (4 * (k + 2)) → ℝ := fun _ i ↦ y₁ (finProdFinEquiv.symm i).1
  let S_xx : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S_xY0 : Fin 2 → ℝ := ![2, 0]; let S_xY1 : Fin 2 → ℝ := ![0, 1]
  have hn1 : ∀ k : ℕ, 1 ≤ k + 2 := fun _ ↦ by omega
  have hnN : ∀ k : ℕ, k + 2 < Fintype.card (Fin (4 * (k + 2))) := fun k ↦ by
    rw [Fintype.card_fin]; omega
  have hN : Tendsto (fun k : ℕ ↦ (Fintype.card (Fin (4 * (k + 2))) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  have he₁ : Tendsto (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) / (Fintype.card (Fin (4 * (k + 2))) : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ Eq.symm <| by
      rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [Nat.cast_ne_zero.mpr (by omega : k + 2 ≠ 0)]
  have hratio : Tendsto (fun k : ℕ ↦ ((Fintype.card (Fin (4 * (k + 2))) : ℝ) - 1)⁻¹ *
      (Fintype.card (Fin (4 * (k + 2))) : ℝ)) atTop (𝓝 1) := by
    refine (show Tendsto (fun k : ℕ ↦ (1 - 1 / (Fintype.card (Fin (4 * (k + 2))) : ℝ))⁻¹)
        atTop (𝓝 1) by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN)).inv₀ (by norm_num)).congr fun k ↦ ?_
    have h8 : (8 : ℝ) ≤ (Fintype.card (Fin (4 * (k + 2))) : ℝ) := by
      rw [Fintype.card_fin]; norm_cast; omega
    field_simp [show (Fintype.card (Fin (4 * (k + 2))) : ℝ) ≠ 0 by linarith,
      show (Fintype.card (Fin (4 * (k + 2))) : ℝ) - 1 ≠ 0 by linarith]
  have hcov_tile : ∀ (f g : Fin 4 → ℝ) (c : ℝ),
      (∑ a : Fin 4, f a = 0) → (∑ a : Fin 4, g a = 0) →
      ((1 / 4 : ℝ) * ∑ a : Fin 4, f a * g a = c) →
      Tendsto (fun k : ℕ ↦ finPopCov (fun i : Fin (4 * (k + 2)) ↦ f (finProdFinEquiv.symm i).1)
          (fun i : Fin (4 * (k + 2)) ↦ g (finProdFinEquiv.symm i).1)) atTop (𝓝 c) :=
    fun f g c hf hg hc ↦ by
      have hlim := hratio.mul_const c; rw [one_mul] at hlim
      refine hlim.congr fun k ↦ ?_
      rw [finPopCov_apply, show finPopMean (fun i : Fin (4 * (k + 2)) ↦
          f (finProdFinEquiv.symm i).1) = 0 by
        rw [finPopMean_apply, sum_fin_four_mul' f, hf, mul_zero, mul_zero],
        show finPopMean (fun i : Fin (4 * (k + 2)) ↦ g (finProdFinEquiv.symm i).1) = 0 by
        rw [finPopMean_apply, sum_fin_four_mul' g, hg, mul_zero, mul_zero], ← hc]
      simp only [sub_zero, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      rw [sum_fin_four_mul' (fun a ↦ f a * g a)]; ring
  have hmean_tile : ∀ (f : Fin 4 → ℝ), (∑ a : Fin 4, f a ≤ 400) →
      ∀ᶠ k in atTop, finPopMean (fun i : Fin (4 * (k + 2)) ↦ f (finProdFinEquiv.symm i).1) ≤ 100 :=
    fun f hf ↦ Eventually.of_forall fun k ↦ by
      rw [finPopMean_apply, sum_fin_four_mul' f, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (4 * ((k + 2 : ℕ) : ℝ))⁻¹ * (((k + 2 : ℕ) : ℝ) * ∑ a : Fin 4, f a) =
        (∑ a : Fin 4, f a) / 4 by field_simp [hk]]; linarith
  have hw0 : ∑ a : Fin 4, w₀ a = 0 := by simp [w₀, Fin.sum_univ_four]
  have hw1 : ∑ a : Fin 4, w₁ a = 0 := by simp [w₁, Fin.sum_univ_four]
  have hy0s : ∑ a : Fin 4, y₀ a = 0 := by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num
  have hy1s : ∑ a : Fin 4, y₁ a = 0 := by simp [y₁, w₁, w₂, Fin.sum_univ_four]
  have hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) atTop (𝓝 (S_xx j m)) := by
    intro j m; fin_cases j <;> fin_cases m <;>
      simp only [x, S_xx, finPopVecVar_apply, finPopVecCov_apply, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff]
    · exact hcov_tile w₀ w₀ 1 hw0 hw0 (by simp [w₀, Fin.sum_univ_four]; norm_num)
    · exact hcov_tile w₀ w₁ 0 hw0 hw1 (by simp [w₀, w₁, Fin.sum_univ_four])
    · exact hcov_tile w₁ w₀ 0 hw1 hw0 (by simp [w₀, w₁, Fin.sum_univ_four])
    · exact hcov_tile w₁ w₁ 1 hw1 hw1 (by simp [w₁, Fin.sum_univ_four]; norm_num)
  have hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) atTop (𝓝 (S_xY0 j)) := by
    intro j; fin_cases j <;> simp only [x, Y₀, S_xY0, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hcov_tile w₀ y₀ 2 hw0 hy0s (by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num)
    · exact hcov_tile w₁ y₀ 0 hw1 hy0s (by simp [y₀, w₀, w₁, w₂, Fin.sum_univ_four])
  have hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) atTop (𝓝 (S_xY1 j)) := by
    intro j; fin_cases j <;> simp only [x, Y₁, S_xY1, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hcov_tile w₀ y₁ 0 hw0 hy1s (by simp [y₁, w₀, w₁, w₂, Fin.sum_univ_four])
    · exact hcov_tile w₁ y₁ 1 hw1 hy1s (by simp [y₁, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) atTop (𝓝 (5 : ℝ)) := by
    simpa only [finPopVar_apply] using
      hcov_tile y₀ y₀ 5 hy0s hy0s (by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num)
  have hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) atTop (𝓝 (2 : ℝ)) := by
    simpa only [finPopVar_apply] using
      hcov_tile y₁ y₁ 2 hy1s hy1s (by simp [y₁, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) atTop (𝓝 (1 : ℝ)) :=
    hcov_tile y₁ y₀ 1 hy1s hy0s (by simp [y₀, y₁, w₀, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have hx4 : ∀ᶠ k in atTop,
      finPopMean (fun i ↦ ∑ j : Fin 2, x k i j ^ 4) ≤ (100 : ℝ) := by
    simpa only [show ∀ k, (fun i : Fin (4 * (k + 2)) ↦ ∑ j : Fin 2, x k i j ^ 4) =
      fun i ↦ w₀ (finProdFinEquiv.symm i).1 ^ 4 + w₁ (finProdFinEquiv.symm i).1 ^ 4 from
      fun _ ↦ funext fun _ ↦ by simp [x, Fin.sum_univ_two]] using
      hmean_tile (fun a ↦ w₀ a ^ 4 + w₁ a ^ 4) (by simp [w₀, w₁, Fin.sum_univ_four]; norm_num)
  have hY0_4 : ∀ᶠ k in atTop, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ (100 : ℝ) :=
    hmean_tile (fun a ↦ y₀ a ^ 4) (by simp [y₀, w₀, w₂, Fin.sum_univ_four]; norm_num)
  have hY1_4 : ∀ᶠ k in atTop, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ (100 : ℝ) :=
    hmean_tile (fun a ↦ y₁ a ^ 4) (by simp [y₁, w₁, w₂, Fin.sum_univ_four]; norm_num)
  have htau_pos : 0 < limTauVar (5 : ℝ) 2 1 := by
    simp only [limTauVar_apply]; norm_num
  have hadj_nn : 0 ≤ limAdjustedTauVar S_xx S_xY0 S_xY1 5 2 1
      (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1) :=
    limAdjustedTauVar_nonneg_of_tendsto Matrix.PosDef.one hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hS_Y10
  exact ⟨x, Y₀, Y₁, S_xx, S_xY0, S_xY1, 5, 2, 1, hnN, Matrix.PosDef.one, htau_pos, hadj_nn,
    tendstoInProb_neymanEhwStdError_sq hn1 hnN hN (by norm_num) (by norm_num) he₁
      hS_Y00 hS_Y11 hY0_4 hY1_4,
    tendstoInProb_fisherEhwStdError_sq hn1 hnN hN (by norm_num) (by norm_num) he₁
      Matrix.PosDef.one hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hx4 hY0_4 hY1_4,
    tendstoInProb_linEhwStdError_sq hn1 hnN hN (by norm_num) (by norm_num) he₁
      Matrix.PosDef.one hS_xx hS_xY0 hS_xY1 hS_Y00 hS_Y11 hx4 hY0_4 hY1_4⟩

end NonVacuityWitness

end ProbabilityTheory
