module

public import PaperLib.Probability.RandomMatrixUniversality.BulkTensorApprox
public import PaperLib.Probability.RandomMatrixUniversality.GoeBulkGenerating

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Uniform Bulk Convergence of GOE Empirical `k`-Point Correlations

This module completes the finite-`N` GOE (`β = 1`) bulk correlation convergence:
1. Uniform convergence of `rademacherFredholmC (n + 1) k u R φ s z` to `sineFredholmC k R φ s z`
   on `(u, z) ∈ Icc a₀ b₀ ×ˢ Metric.closedBall 0 r₁` (`Icc a₀ b₀ ⊂ (-2, 2)`).
2. Cauchy derivative estimates applied to the analytic generating function
   `goeGenAvgZ (n + 1) k u φ`, proving `tendstoUniformlyOn_goe_empiricalCorrelationSum_tensor`
   with a limit independent of `u`.
3. Stone--Weierstrass bump approximation (`BulkTensorApprox.exists_bump_and_tensorSum_approx`)
   upgrading uniform convergence to arbitrary `O ∈ C_c(ℝ^k)`
   (`tendstoUniformlyOn_goe_empiricalCorrelationSum` and `tendsto_goe_empiricalCorrelationSum`).
-/

@[expose] public section
noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

private lemma continuous_rademacherComb' {k : ℕ} {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ r, Continuous (φ r)) (s : Fin k → Bool) : Continuous (rademacherComb φ s) := by
  have heq : rademacherComb φ s = fun x ↦ ∑ r : Fin k, rademacherBit (s r) * φ r x := by
    ext x; rfl
  rw [heq]
  exact continuous_finsetSum _ fun r _ ↦ continuous_const.mul (hφ r)

private lemma abs_rademacherComb_le' {k : ℕ} {φ : Fin k → ℝ → ℝ} {M : Fin k → ℝ}
    (hφ_bd : ∀ r x, |φ r x| ≤ M r) (s : Fin k → Bool) (x : ℝ) :
    |rademacherComb φ s x| ≤ ∑ r : Fin k, M r := by
  have heq : rademacherComb φ s x = ∑ r : Fin k, rademacherBit (s r) * φ r x := rfl
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul]
  have hb : |rademacherBit (s r)| = 1 := by rw [rademacherBit_def]; cases s r <;> norm_num
  rw [hb, one_mul]
  exact hφ_bd r x

/-! ### Part 1: Determinant perturbation and uniform Fredholm convergence -/

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hf : ∀ i ∈ s, ‖f i‖ ≤ B)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ B) (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ d) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * B ^ (s.card - 1) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have hfa : ‖f a‖ ≤ B := hf a (Finset.mem_insert_self a t)
    have hga : ‖g a‖ ≤ B := hg a (Finset.mem_insert_self a t)
    have hfga : ‖f a - g a‖ ≤ d := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, ‖f i‖ ≤ B := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, ‖g i‖ ≤ B := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, ‖f i - g i‖ ≤ d :=
      fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hprod_f : ‖∏ i ∈ t, f i‖ ≤ B ^ t.card := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) hft).trans (by simp)
    have hdecomp : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
        (f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) := by ring
    rw [hdecomp]
    calc ‖(f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)‖
        ≤ ‖(f a - g a) * ∏ i ∈ t, f i‖ +
            ‖g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)‖ := norm_add_le _ _
      _ = ‖f a - g a‖ * ‖∏ i ∈ t, f i‖ +
            ‖g a‖ * ‖∏ i ∈ t, f i - ∏ i ∈ t, g i‖ := by rw [norm_mul, norm_mul]
      _ ≤ d * B ^ t.card + B * ((t.card : ℝ) * B ^ (t.card - 1) * d) := by
          gcongr
          exact ih hft hgt hfgt
      _ ≤ ((t.card + 1 : ℕ) : ℝ) * B ^ (t.card + 1 - 1) * d := by
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rcases Nat.eq_zero_or_pos t.card with h0 | hpos
          · rw [h0]; simp
          · have hpow : B * B ^ (t.card - 1) = B ^ t.card := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            have heq : d * B ^ t.card + B * ((t.card : ℝ) * B ^ (t.card - 1) * d) =
                ((t.card : ℝ) + 1) * B ^ t.card * d := by
              calc d * B ^ t.card + B * ((t.card : ℝ) * B ^ (t.card - 1) * d)
                  = d * B ^ t.card + (t.card : ℝ) * (B * B ^ (t.card - 1)) * d := by ring
                _ = ((t.card : ℝ) + 1) * B ^ t.card * d := by rw [hpow]; ring
            exact heq.le

private lemma norm_det_sub_det_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) {M₀ d : ℝ}
    (hM : 0 ≤ M₀) (hd : 0 ≤ d) (hA : ∀ i j, ‖A i j‖ ≤ M₀)
    (hB : ∀ i j, ‖B i j‖ ≤ M₀) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ d) :
    ‖A.det - B.det‖ ≤ (m.factorial : ℝ) * (m : ℝ) * M₀ ^ (m - 1) * d := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin m),
        ‖Equiv.Perm.sign σ • (∏ i : Fin m, A (σ i) i) -
          Equiv.Perm.sign σ • (∏ i : Fin m, B (σ i) i)‖
      ≤ ∑ _σ : Equiv.Perm (Fin m), (m : ℝ) * M₀ ^ (m - 1) * d := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsn : ‖Equiv.Perm.sign σ • (∏ i : Fin m, A (σ i) i) -
            Equiv.Perm.sign σ • (∏ i : Fin m, B (σ i) i)‖ =
            ‖∏ i : Fin m, A (σ i) i - ∏ i : Fin m, B (σ i) i‖ := by
          rw [Units.smul_def, Units.smul_def, ← zsmul_sub]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp only [h, Units.val_one, one_zsmul]
          · simp only [h, Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, norm_neg]
        rw [hsn]
        simpa [Finset.card_univ, Fintype.card_fin] using
          norm_prod_sub_prod_le Finset.univ (fun i ↦ A (σ i) i) (fun i ↦ B (σ i) i)
            hM hd (fun i _ ↦ hA (σ i) i) (fun i _ ↦ hB (σ i) i) (fun i _ ↦ hAB (σ i) i)
    _ = (m.factorial : ℝ) * (m : ℝ) * M₀ ^ (m - 1) * d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma norm_measureFredholmTermC_sub_le {R M₀ d : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M₀)
    (hd : 0 ≤ d) {K₁ K₂ : (ℝ × Fin 2) → (ℝ × Fin 2) → ℂ}
    (hKm₁ : Measurable (Function.uncurry K₁)) (hKm₂ : Measurable (Function.uncurry K₂))
    (hK₁ : ∀ p q, ‖K₁ p q‖ ≤ M₀) (hK₂ : ∀ p q, ‖K₂ p q‖ ≤ M₀)
    (hK₁₂ : ∀ p q, ‖K₁ p q - K₂ p q‖ ≤ d) (m : ℕ) :
    ‖measureFredholmTermC (twBlockMeasIoc (-R) R) K₁ m -
      measureFredholmTermC (twBlockMeasIoc (-R) R) K₂ m‖ ≤
      (4 * R) ^ m * (m.factorial : ℝ) * (m : ℝ) * M₀ ^ (m - 1) * d := by
  have _ := isFiniteMeasure_twBlockMeasIoc (-R) R
  rw [measureFredholmTermC_def, measureFredholmTermC_def]
  have hint : ∀ (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℂ),
      Measurable (Function.uncurry K) → (∀ p q, ‖K p q‖ ≤ M₀) →
      Integrable (fun x : Fin m → ℝ × Fin 2 ↦ (Matrix.of fun i j ↦ K (x i) (x j)).det)
        (Measure.pi (fun _ ↦ twBlockMeasIoc (-R) R)) := fun K hKm hK ↦ by
    have hm_det : Measurable fun x : Fin m → ℝ × Fin 2 ↦
        (Matrix.of fun i j ↦ K (x i) (x j)).det := by
      simp_rw [Matrix.det_apply]
      refine Finset.measurable_sum _ fun σ _ ↦ ?_
      refine Measurable.const_smul ?_ _
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      exact Measurable.comp (g := Function.uncurry K)
        (f := fun x : Fin m → ℝ × Fin 2 ↦ (x (σ i), x i)) hKm
        ((measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i))
    refine Integrable.of_bound hm_det.aestronglyMeasurable ((m.factorial : ℝ) * M₀ ^ m)
      (ae_of_all _ fun x ↦ ?_)
    rw [Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin m),
          ‖Equiv.Perm.sign σ • ∏ i : Fin m, K (x (σ i)) (x i)‖
        ≤ ∑ _σ : Equiv.Perm (Fin m), M₀ ^ m := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsn : ‖Equiv.Perm.sign σ • ∏ i : Fin m, K (x (σ i)) (x i)‖ =
              ∏ i : Fin m, ‖K (x (σ i)) (x i)‖ := by
            rw [Units.smul_def]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
            · simp only [h, Units.val_one, one_zsmul, norm_prod]
            · simp only [h, Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, norm_neg,
                norm_prod]
          rw [hsn]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun i _ ↦ hK _ _).trans (by simp)
      _ = (m.factorial : ℝ) * M₀ ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  rw [← integral_sub (hint K₁ hKm₁ hK₁) (hint K₂ hKm₂ hK₂)]
  have hpi_real : (Measure.pi (fun _ : Fin m ↦ twBlockMeasIoc (-R) R)).real Set.univ =
      (4 * R) ^ m := by
    rw [Measure.real, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      twBlockMeasIoc_univ_eq (by linarith : -R ≤ R), ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith)]
    ring_nf
  calc ‖∫ x : Fin m → ℝ × Fin 2,
          ((Matrix.of fun i j ↦ K₁ (x i) (x j)).det -
            (Matrix.of fun i j ↦ K₂ (x i) (x j)).det)
          ∂Measure.pi (fun _ ↦ twBlockMeasIoc (-R) R)‖
      ≤ ∫ x : Fin m → ℝ × Fin 2,
          ‖(Matrix.of fun i j ↦ K₁ (x i) (x j)).det -
            (Matrix.of fun i j ↦ K₂ (x i) (x j)).det‖
          ∂Measure.pi (fun _ ↦ twBlockMeasIoc (-R) R) := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : Fin m → ℝ × Fin 2,
          ((m.factorial : ℝ) * (m : ℝ) * M₀ ^ (m - 1) * d)
          ∂Measure.pi (fun _ ↦ twBlockMeasIoc (-R) R) := by
        refine integral_mono ((hint K₁ hKm₁ hK₁).sub (hint K₂ hKm₂ hK₂)).norm
          (integrable_const _) fun x ↦ ?_
        exact norm_det_sub_det_le _ _ hM hd (fun i j ↦ hK₁ _ _) (fun i j ↦ hK₂ _ _)
          (fun i j ↦ hK₁₂ _ _)
    _ = (4 * R) ^ m * (m.factorial : ℝ) * (m : ℝ) * M₀ ^ (m - 1) * d := by
        rw [integral_const, smul_eq_mul, hpi_real]; ring

private lemma goeSine_uniform_bound {R : ℝ} (_hR : 0 < R) :
    ∀ p q : ℝ × Fin 2, p.1 ∈ Ioc (-R) R → q.1 ∈ Ioc (-R) R →
      |blockKernel2 goeSineS goeSineD goeSineI p q| ≤
        max (1 + Real.pi ^ 2 * (2 * R)) (2 * R + 1) := by
  intro ⟨s₁, d₁⟩ ⟨t₁, d₂⟩ hs ht
  have hst : |s₁ - t₁| ≤ 2 * R :=
    abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hS : |goeSineS s₁ t₁| ≤ 1 := by
    rw [goeSineS_def]; exact abs_sineKernel_le_one s₁ t₁
  have hS' : |goeSineS t₁ s₁| ≤ 1 := by
    rw [goeSineS_def]; exact abs_sineKernel_le_one t₁ s₁
  have hD : |goeSineD s₁ t₁| ≤ Real.pi ^ 2 * (2 * R) :=
    (abs_goeSineD_le s₁ t₁).trans (mul_le_mul_of_nonneg_left hst (by positivity))
  have hIS : |goeSineISmooth s₁ t₁| ≤ |s₁ - t₁| := by
    rw [goeSineISmooth_eq_zero_sub]
    have h1 : ∀ v ∈ uIcc (0 : ℝ) (s₁ - t₁), ‖sineKernel v 0‖ ≤ (1 : ℝ) :=
      fun v _ ↦ by rw [Real.norm_eq_abs]; exact abs_sineKernel_le_one v 0
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv ↦
      h1 v (Set.uIoc_subset_uIcc hv))
    simpa [Real.norm_eq_abs] using h2
  have hI : |goeSineI s₁ t₁| ≤ 2 * R + 1 := by
    rw [goeSineI_def]
    have hsk : |skewSign (s₁ - t₁)| ≤ 1 := by rw [skewSign_def]; split_ifs <;> norm_num
    exact (abs_sub _ _).trans (by linarith)
  have hd1 : d₁ = 0 ∨ d₁ = 1 := by fin_cases d₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hd2 : d₂ = 0 ∨ d₂ = 1 := by fin_cases d₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
    simp only [blockKernel2_zero_zero, blockKernel2_zero_one,
      blockKernel2_one_zero, blockKernel2_one_one]
  · exact hS.trans (le_trans (by linarith [show 0 ≤ Real.pi ^ 2 * (2 * R) by positivity])
      (le_max_left _ _))
  · exact hD.trans (le_trans (by linarith) (le_max_left _ _))
  · exact hI.trans (le_max_right _ _)
  · exact hS'.trans (le_trans (by linarith [show 0 ≤ Real.pi ^ 2 * (2 * R) by positivity])
      (le_max_left _ _))

private lemma measurable_blockKernel2' {S D I : ℝ → ℝ → ℝ}
    (hS : Measurable (Function.uncurry S)) (hD : Measurable (Function.uncurry D))
    (hI : Measurable (Function.uncurry I)) :
    Measurable (Function.uncurry (blockKernel2 S D I)) := by
  let g : (ℝ × Fin 2) × (ℝ × Fin 2) → ℝ := fun ⟨⟨x, a⟩, ⟨y, b⟩⟩ ↦
    if a = 0 then (if b = 0 then S x y else D x y) else (if b = 0 then I x y else S y x)
  have heq : Function.uncurry (blockKernel2 S D I) = g := by
    ext ⟨⟨x, a⟩, ⟨y, b⟩⟩
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [g, blockKernel2_zero_zero, blockKernel2_zero_one,
        blockKernel2_one_zero, blockKernel2_one_one]
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton 0).preimage (measurable_snd.comp measurable_fst))
    (Measurable.ite ((measurableSet_singleton 0).preimage (measurable_snd.comp measurable_snd))
      (hS.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
      (hD.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))
    (Measurable.ite ((measurableSet_singleton 0).preimage (measurable_snd.comp measurable_snd))
      (hI.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
      (hS.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))))

private lemma measurable_goeBlockKerC' {S D I : ℝ → ℝ → ℝ} {R : ℝ} (z : ℂ) {k : ℕ}
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r)) (s : Fin k → Bool)
    (hS : Measurable (Function.uncurry S)) (hD : Measurable (Function.uncurry D))
    (hI : Measurable (Function.uncurry I)) :
    Measurable (Function.uncurry (goeBlockKerC S D I R z φ s)) := by
  have hmSet : MeasurableSet
      {p : (ℝ × Fin 2) × (ℝ × Fin 2) | p.1.1 ∈ Ioc (-R) R ∧ p.2.1 ∈ Ioc (-R) R} :=
    (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd))
  have hmRad : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      (-(rademacherComb φ s p.2.1 : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_rademacherComb' hφ s).measurable.comp
        (measurable_fst.comp measurable_snd))).neg
  have hmBlk : Measurable fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
      Complex.ofReal (Function.uncurry (blockKernel2 S D I) p) :=
    Complex.continuous_ofReal.measurable.comp (measurable_blockKernel2' hS hD hI)
  have heq : Function.uncurry (goeBlockKerC S D I R z φ s) =
      fun p ↦ if p.1.1 ∈ Ioc (-R) R ∧ p.2.1 ∈ Ioc (-R) R then
        z * (-(rademacherComb φ s p.2.1 : ℂ)) *
          Complex.ofReal (Function.uncurry (blockKernel2 S D I) p)
      else 0 := rfl
  rw [heq]
  exact Measurable.ite hmSet ((measurable_const.mul hmRad).mul hmBlk) measurable_const

private lemma measurable_goeBlockKerC_rescaled {N k : ℕ} (hN : 1 ≤ N)
    {a₀ b₀ u R : ℝ} (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hu : u ∈ Icc a₀ b₀)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r)) (s : Fin k → Bool) (z : ℂ) :
    Measurable (Function.uncurry
      (goeBlockKerC (rescaledGoeS N u) (rescaledGoeD N u) (rescaledGoeI N u) R z φ s)) := by
  have hu_Ioo : u ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ha₀, hu.1], by linarith [hb₀, hu.2]⟩
  have hα : 0 < goeBulkAlpha N u := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hρ : 0 < stdSemicircleDensity u := stdSemicircleDensity_pos_iff.mpr hu_Ioo
    rw [goeBulkAlpha_def]; positivity
  have hc : Continuous (fun p : ℝ × ℝ ↦ (goeBulkCoord N u p.1, goeBulkCoord N u p.2)) := by
    refine Continuous.prodMk ?_ ?_ <;>
      exact continuous_const.add ((by fun_prop : Continuous _).div_const _)
  have hmS : Measurable (Function.uncurry (rescaledGoeS N u)) :=
    (continuous_const.mul ((continuous_goeKernelS N).comp hc) :
      Continuous (Function.uncurry (rescaledGoeS N u))).measurable
  have hmD : Measurable (Function.uncurry (rescaledGoeD N u)) :=
    (continuous_const.mul ((continuous_goeKernelD N).comp hc) :
      Continuous (Function.uncurry (rescaledGoeD N u))).measurable
  have hmIS : Measurable (Function.uncurry (rescaledGoeISmooth N u)) :=
    ((continuous_goeKernelISmooth N).comp hc :
      Continuous (Function.uncurry (rescaledGoeISmooth N u))).measurable
  have hm_skew : Measurable skewSign := by
    have heq : skewSign =
        fun x : ℝ ↦ if 0 < x then (1 / 2 : ℝ) else if x < 0 then -1 / 2 else 0 := by
      ext x; rw [skewSign_def]; split_ifs <;> ring
    rw [heq]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hmI : Measurable (Function.uncurry (rescaledGoeI N u)) := by
    have heq : Function.uncurry (rescaledGoeI N u) =
        fun p : ℝ × ℝ ↦
          Function.uncurry (rescaledGoeISmooth N u) p - skewSign (p.1 - p.2) := by
      ext p; exact rescaledGoeI_eq_sub_skewSign hα p.1 p.2
    rw [heq]
    exact hmIS.sub (hm_skew.comp (measurable_fst.sub measurable_snd))
  exact measurable_goeBlockKerC' z hφ s hmS hmD hmI

private lemma measurable_goeBlockKerC_sine {R : ℝ} {k : ℕ}
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r)) (s : Fin k → Bool) (z : ℂ) :
    Measurable (Function.uncurry (goeBlockKerC goeSineS goeSineD goeSineI R z φ s)) := by
  have hm_skew : Measurable skewSign := by
    have heq : skewSign =
        fun x : ℝ ↦ if 0 < x then (1 / 2 : ℝ) else if x < 0 then -1 / 2 else 0 := by
      ext x; rw [skewSign_def]; split_ifs <;> ring
    rw [heq]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hmI : Measurable (Function.uncurry goeSineI) := by
    have heq : Function.uncurry goeSineI =
        fun p : ℝ × ℝ ↦ Function.uncurry goeSineISmooth p - skewSign (p.1 - p.2) := by
      ext p; exact goeSineI_def p.1 p.2
    rw [heq]
    exact continuous_goeSineISmooth.measurable.sub
      (hm_skew.comp (measurable_fst.sub measurable_snd))
  exact measurable_goeBlockKerC' z hφ s continuous_sineKernel.measurable
    continuous_goeSineD.measurable hmI

/-- For small uniform radius `r₀`, `rademacherFredholmC (n + 1)` converges uniformly to
`sineFredholmC` on `Icc a₀ b₀ ×ˢ Metric.closedBall 0 r₀`, with both staying within
`1 / 2` of `1`. -/
lemma tendstoUniformlyOn_rademacherFredholmC {k : ℕ} {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    {M : Fin k → ℝ} (hφ_bd : ∀ r x, |φ r x| ≤ M r) :
    ∃ r₀ > 0, r₀ ≤ 2 ∧
      (∀ N ≥ 1, ∀ u ∈ Icc a₀ b₀, ∀ s z, z ∈ Metric.ball (0 : ℂ) r₀ →
        ‖rademacherFredholmC N k u R φ s z - 1‖ < 1 / 2) ∧
      (∀ s z, z ∈ Metric.ball (0 : ℂ) r₀ →
        ‖sineFredholmC k R φ s z - 1‖ < 1 / 2) ∧
      ∀ s : Fin k → Bool,
        TendstoUniformlyOn
          (fun n (p : ℝ × ℂ) ↦ rademacherFredholmC (n + 1) k p.1 R φ s p.2)
          (fun p : ℝ × ℂ ↦ sineFredholmC k R φ s p.2)
          atTop (Icc a₀ b₀ ×ˢ Metric.closedBall 0 r₀) := by
  obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ := exists_uniform_bulk_bound_rescaledGoe ha₀ hb₀ hR
  set C₁ : ℝ := max (1 + Real.pi ^ 2 * (2 * R)) (2 * R + 1)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set Cmax : ℝ := max C₀ C₁
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  set Bψ : ℝ := ∑ r : Fin k, M r
  have hBψ : 0 ≤ Bψ := Finset.sum_nonneg fun r _ ↦ (abs_nonneg _).trans (hφ_bd r 0)
  set r₀ : ℝ := min 2 (1 / (32 * (Bψ + 1) * Cmax * R))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le : r₀ ≤ 2 := min_le_left _ _
  have hr₀_q : r₀ * Bψ * Cmax * (4 * R) ≤ 1 / 8 := by
    have h1 : r₀ ≤ 1 / (32 * (Bψ + 1) * Cmax * R) := min_le_right _ _
    have h2 : r₀ * (Bψ + 1) * Cmax * (4 * R) ≤ 1 / 8 := by
      calc r₀ * (Bψ + 1) * Cmax * (4 * R)
          ≤ (1 / (32 * (Bψ + 1) * Cmax * R)) * (Bψ + 1) * Cmax * (4 * R) := by gcongr
        _ = 1 / 8 := by
          have hb1 : Bψ + 1 ≠ 0 := by positivity
          have hc1 : Cmax ≠ 0 := hCmax_pos.ne'
          have hr1 : R ≠ 0 := hR.ne'
          field_simp [hb1, hc1, hr1]; norm_num
    nlinarith [show 0 ≤ r₀ * Cmax * (4 * R) by positivity]
  have hK_N_bd : ∀ N ≥ 1, ∀ u ∈ Icc a₀ b₀, ∀ s z,
      z ∈ Metric.closedBall (0 : ℂ) r₀ → ∀ p q : ℝ × Fin 2,
        ‖goeBlockKerC (rescaledGoeS N u) (rescaledGoeD N u)
          (rescaledGoeI N u) R z φ s p q‖ ≤ r₀ * Bψ * Cmax := by
    intro N hN u hu s z hz p q
    simp only [goeBlockKerC_def]
    split_ifs with hpq
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      have hz' : ‖z‖ ≤ r₀ := by simpa using hz
      have h1 : |rademacherComb φ s q.1| ≤ Bψ := abs_rademacherComb_le' hφ_bd s q.1
      have h2 : |blockKernel2 (rescaledGoeS N u) (rescaledGoeD N u)
          (rescaledGoeI N u) p q| ≤ Cmax := by
        rcases p with ⟨s₁, d₁⟩
        rcases q with ⟨t₁, d₂⟩
        have hs' : s₁ ∈ Icc (-R) R := Ioc_subset_Icc_self hpq.1
        have ht' : t₁ ∈ Icc (-R) R := Ioc_subset_Icc_self hpq.2
        obtain ⟨ha, hb, _, hd⟩ := hC₀_bd N hN u hu s₁ hs' t₁ ht'
        obtain ⟨ha', _, _, _⟩ := hC₀_bd N hN u hu t₁ ht' s₁ hs'
        have hd1 : d₁ = 0 ∨ d₁ = 1 := by
          fin_cases d₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hd2 : d₂ = 0 ∨ d₂ = 1 := by
          fin_cases d₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
          simp only [blockKernel2_zero_zero, blockKernel2_zero_one,
            blockKernel2_one_zero, blockKernel2_one_one]
        · exact ha.trans (le_max_left _ _)
        · exact hb.trans (le_max_left _ _)
        · exact hd.trans (le_max_left _ _)
        · exact ha'.trans (le_max_left _ _)
      exact (by gcongr : ‖z‖ * |rademacherComb φ s q.1| * |blockKernel2 _ _ _ p q| ≤
        r₀ * Bψ * Cmax)
    · simp only [norm_zero]; positivity
  have hK_sin_bd : ∀ s z, z ∈ Metric.closedBall (0 : ℂ) r₀ → ∀ p q : ℝ × Fin 2,
      ‖goeBlockKerC goeSineS goeSineD goeSineI R z φ s p q‖ ≤ r₀ * Bψ * Cmax := by
    intro s z hz p q
    simp only [goeBlockKerC_def]
    split_ifs with hpq
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      have hz' : ‖z‖ ≤ r₀ := by simpa using hz
      have h1 : |rademacherComb φ s q.1| ≤ Bψ := abs_rademacherComb_le' hφ_bd s q.1
      have h2 : |blockKernel2 goeSineS goeSineD goeSineI p q| ≤ Cmax :=
        (goeSine_uniform_bound hR p q hpq.1 hpq.2).trans (le_max_right _ _)
      exact (by gcongr : ‖z‖ * |rademacherComb φ s q.1| * |blockKernel2 _ _ _ p q| ≤
        r₀ * Bψ * Cmax)
    · simp only [norm_zero]; positivity
  refine ⟨r₀, hr₀_pos, hr₀_le, ?_, ?_, ?_⟩
  · intro N hN u hu s z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) r₀ := Metric.ball_subset_closedBall hz
    have hbd := norm_measureFredholmDetC_sub_one_le hR.le (by positivity)
      (measurable_goeBlockKerC_rescaled hN ha₀ hb₀ hu hφ s z)
      (hK_N_bd N hN u hu s z hz') (by linarith)
    exact hbd.trans_lt (by linarith)
  · intro s z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) r₀ := Metric.ball_subset_closedBall hz
    have hbd := norm_measureFredholmDetC_sub_one_le hR.le (by positivity)
      (measurable_goeBlockKerC_sine hφ s z)
      (hK_sin_bd s z hz') (by linarith)
    exact hbd.trans_lt (by linarith)
  · intro s
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set M₀ : ℝ := r₀ * Bψ * Cmax
    have hM₀_nn : 0 ≤ M₀ := by positivity
    set q : ℝ := M₀ * (4 * R)
    have hq_nn : 0 ≤ q := by positivity
    have hq_le : q ≤ 1 / 8 := hr₀_q
    have hq_lt1 : q < 1 := by linarith
    have hpow_tend : Tendsto (fun m : ℕ ↦ (1 / 8 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K_cut, hK_cut⟩ := (Metric.tendsto_atTop.mp hpow_tend) (ε / 8) (by positivity)
    have htail_le : 2 * ∑' m : ℕ, (1 / 8 : ℝ) ^ (m + K_cut) < ε / 2 := by
      have hK_bd : (1 / 8 : ℝ) ^ K_cut < ε / 8 := by
        simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ K_cut)]
          using hK_cut K_cut le_rfl
      have hsum : (∑' m : ℕ, (1 / 8 : ℝ) ^ (m + K_cut)) =
          (1 / 8 : ℝ) ^ K_cut * (8 / 7 : ℝ) := by
        have h1 : (fun m : ℕ ↦ (1 / 8 : ℝ) ^ (m + K_cut)) =
            fun m ↦ (1 / 8 : ℝ) ^ K_cut * (1 / 8 : ℝ) ^ m := by
          ext m; rw [pow_add, mul_comm]
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [hsum]
      nlinarith
    set A_sum : ℝ := ∑ m ∈ Finset.range K_cut, (4 * R) ^ m * (m : ℝ) * M₀ ^ (m - 1) + 1
    have hA_pos : 0 < A_sum := by
      have : 0 ≤ ∑ m ∈ Finset.range K_cut, (4 * R) ^ m * (m : ℝ) * M₀ ^ (m - 1) :=
        Finset.sum_nonneg fun m _ ↦ by positivity
      linarith
    set δk : ℝ := ε / (2 * A_sum)
    have hδk_pos : 0 < δk := by positivity
    set δ : ℝ := δk / (r₀ * (Bψ + 1) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hunifS := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_rescaledGoeS ha₀ hb₀ hR) δ hδ_pos
    have hunifD := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_rescaledGoeD ha₀ hb₀ hR) δ hδ_pos
    have hunifIS := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_rescaledGoeISmooth ha₀ hb₀ hR) δ hδ_pos
    rw [Filter.eventually_atTop] at hunifS hunifD hunifIS
    obtain ⟨N₁, hN₁⟩ := hunifS
    obtain ⟨N₂, hN₂⟩ := hunifD
    obtain ⟨N₃, hN₃⟩ := hunifIS
    refine Filter.eventually_atTop.mpr ⟨max N₁ (max N₂ N₃), fun n hn p hp ↦ ?_⟩
    rcases hp with ⟨hu, hz⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
    have hn3 : N₃ ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
    have hN : 1 ≤ n + 1 := Nat.succ_pos n
    have hu_Ioo : p.1 ∈ Ioo (-2 : ℝ) 2 :=
      ⟨by linarith [ha₀, hu.1], by linarith [hb₀, hu.2]⟩
    have hα : 0 < goeBulkAlpha (n + 1) p.1 := by
      have hN0 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hN
      have hρ : 0 < stdSemicircleDensity p.1 := stdSemicircleDensity_pos_iff.mpr hu_Ioo
      rw [goeBulkAlpha_def]; positivity
    have hdiff_ker : ∀ p' q' : ℝ × Fin 2,
        ‖goeBlockKerC (rescaledGoeS (n + 1) p.1) (rescaledGoeD (n + 1) p.1)
            (rescaledGoeI (n + 1) p.1) R p.2 φ s p' q' -
          goeBlockKerC goeSineS goeSineD goeSineI R p.2 φ s p' q'‖ ≤ δk := by
      intro p' q'
      simp only [goeBlockKerC_def]
      split_ifs with hpq
      · have hs₁ : p'.1 ∈ Icc (-R) R := Ioc_subset_Icc_self hpq.1
        have ht₁ : q'.1 ∈ Icc (-R) R := Ioc_subset_Icc_self hpq.2
        have hmem1 : (p.1, p'.1, q'.1) ∈ Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R) :=
          ⟨hu, hs₁, ht₁⟩
        have hmem2 : (p.1, q'.1, p'.1) ∈ Icc a₀ b₀ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R) :=
          ⟨hu, ht₁, hs₁⟩
        have hS1 : |rescaledGoeS (n + 1) p.1 p'.1 q'.1 - goeSineS p'.1 q'.1| ≤ δ := by
          have := hN₁ n hn1 (p.1, p'.1, q'.1) hmem1
          rw [Real.dist_eq, abs_sub_comm] at this
          exact this.le
        have hS2 : |rescaledGoeS (n + 1) p.1 q'.1 p'.1 - goeSineS q'.1 p'.1| ≤ δ := by
          have := hN₁ n hn1 (p.1, q'.1, p'.1) hmem2
          rw [Real.dist_eq, abs_sub_comm] at this
          exact this.le
        have hD1 : |rescaledGoeD (n + 1) p.1 p'.1 q'.1 - goeSineD p'.1 q'.1| ≤ δ := by
          have := hN₂ n hn2 (p.1, p'.1, q'.1) hmem1
          rw [Real.dist_eq, abs_sub_comm] at this
          exact this.le
        have hI1 : |rescaledGoeI (n + 1) p.1 p'.1 q'.1 - goeSineI p'.1 q'.1| ≤ δ := by
          rw [rescaledGoeI_eq_sub_skewSign hα p'.1 q'.1, goeSineI_def p'.1 q'.1]
          have heq : (rescaledGoeISmooth (n + 1) p.1 p'.1 q'.1 - skewSign (p'.1 - q'.1)) -
              (goeSineISmooth p'.1 q'.1 - skewSign (p'.1 - q'.1)) =
              rescaledGoeISmooth (n + 1) p.1 p'.1 q'.1 - goeSineISmooth p'.1 q'.1 := by ring
          rw [heq]
          have := hN₃ n hn3 (p.1, p'.1, q'.1) hmem1
          rw [Real.dist_eq, abs_sub_comm] at this
          exact this.le
        have hblk : |blockKernel2 (rescaledGoeS (n + 1) p.1) (rescaledGoeD (n + 1) p.1)
            (rescaledGoeI (n + 1) p.1) p' q' -
            blockKernel2 goeSineS goeSineD goeSineI p' q'| ≤ δ := by
          rcases p' with ⟨s₁, d₁⟩; rcases q' with ⟨t₁, d₂⟩
          have hd1 : d₁ = 0 ∨ d₁ = 1 := by
            fin_cases d₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hd2 : d₂ = 0 ∨ d₂ = 1 := by
            fin_cases d₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
          rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
            simp only [blockKernel2_zero_zero, blockKernel2_zero_one,
              blockKernel2_one_zero, blockKernel2_one_one]
          · exact hS1
          · exact hD1
          · exact hI1
          · exact hS2
        have hsub_eq : p.2 * (-(rademacherComb φ s q'.1 : ℂ)) *
            (blockKernel2 (rescaledGoeS (n + 1) p.1) (rescaledGoeD (n + 1) p.1)
              (rescaledGoeI (n + 1) p.1) p' q' : ℂ) -
            p.2 * (-(rademacherComb φ s q'.1 : ℂ)) *
              (blockKernel2 goeSineS goeSineD goeSineI p' q' : ℂ) =
            p.2 * (-(rademacherComb φ s q'.1 : ℂ)) *
              ((blockKernel2 (rescaledGoeS (n + 1) p.1) (rescaledGoeD (n + 1) p.1)
                (rescaledGoeI (n + 1) p.1) p' q' -
                blockKernel2 goeSineS goeSineD goeSineI p' q' : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub_eq, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs]
        have hz' : ‖p.2‖ ≤ r₀ := by simpa using hz
        have hrad : |rademacherComb φ s q'.1| ≤ Bψ := abs_rademacherComb_le' hφ_bd s q'.1
        calc ‖p.2‖ * |rademacherComb φ s q'.1| *
                |blockKernel2 _ _ _ p' q' - blockKernel2 _ _ _ p' q'|
            ≤ r₀ * Bψ * δ := by gcongr
          _ ≤ (r₀ * (Bψ + 1) + 1) * δ := by nlinarith [hr₀_pos.le, hδ_pos.le]
          _ = δk := by
              dsimp only [δ]
              have hden : r₀ * (Bψ + 1) + 1 ≠ 0 := by positivity
              field_simp [hden]
      · simp only [sub_self, norm_zero]; exact hδk_pos.le
    rw [dist_comm, Complex.dist_eq]
    change ‖rademacherFredholmC (n + 1) k p.1 R φ s p.2 - sineFredholmC k R φ s p.2‖ < ε
    rw [rademacherFredholmC_def, sineFredholmC_def,
      measureFredholmDetC_def, measureFredholmDetC_def]
    let K_N := goeBlockKerC (rescaledGoeS (n + 1) p.1) (rescaledGoeD (n + 1) p.1)
      (rescaledGoeI (n + 1) p.1) R p.2 φ s
    let K_inf := goeBlockKerC goeSineS goeSineD goeSineI R p.2 φ s
    have hK_N_m : Measurable (Function.uncurry K_N) :=
      measurable_goeBlockKerC_rescaled hN ha₀ hb₀ hu hφ s p.2
    have hK_inf_m : Measurable (Function.uncurry K_inf) :=
      measurable_goeBlockKerC_sine hφ s p.2
    have hterm_N_bd : ∀ m : ℕ, ‖(-1 : ℂ) ^ m / (m.factorial : ℂ) *
        measureFredholmTermC (twBlockMeasIoc (-R) R) K_N m‖ ≤ (1 / 8 : ℝ) ^ m := fun m ↦ by
      have _ := isFiniteMeasure_twBlockMeasIoc (-R) R
      let w : (ℝ × Fin 2) → ℝ := fun _ ↦ Real.sqrt M₀
      have hw0 : ∀ x, 0 ≤ w x := fun _ ↦ Real.sqrt_nonneg _
      have hw_sq : ∀ x y, w x * w y = M₀ := fun _ _ ↦ Real.mul_self_sqrt hM₀_nn
      have hint_w : Integrable (fun x ↦ w x * w x) (twBlockMeasIoc (-R) R) :=
        (integrable_const M₀).congr (ae_of_all _ fun x ↦ (hw_sq x x).symm)
      have hI : ∫ x, w x * w x ∂(twBlockMeasIoc (-R) R) = q := by
        simp_rw [hw_sq, integral_const, smul_eq_mul]
        rw [Measure.real, twBlockMeasIoc_univ_eq (by linarith : -R ≤ R),
          ENNReal.toReal_ofReal (by linarith)]
        dsimp only [q]; ring
      have hm := norm_measureFredholmTermC_le hK_N_m hw0 hw0
        (fun x y ↦ (hK_N_bd (n + 1) hN p.1 hu s p.2 hz x y).trans_eq (hw_sq x y).symm) hint_w m
      rw [hI] at hm
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      calc (1 : ℝ) / (m.factorial : ℝ) *
              ‖measureFredholmTermC (twBlockMeasIoc (-R) R) K_N m‖
          ≤ (1 / (m.factorial : ℝ)) * ((m : ℝ) ^ ((m : ℝ) / 2) * q ^ m) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = ((m : ℝ) ^ ((m : ℝ) / 2) / (m.factorial : ℝ)) * q ^ m := by ring
        _ ≤ 1 * (1 / 8 : ℝ) ^ m := by
            gcongr
            rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos m))]
            exact rpow_half_le_factorial m
        _ = (1 / 8 : ℝ) ^ m := one_mul _
    have hterm_inf_bd : ∀ m : ℕ, ‖(-1 : ℂ) ^ m / (m.factorial : ℂ) *
        measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf m‖ ≤ (1 / 8 : ℝ) ^ m :=
      fun m ↦ by
      have _ := isFiniteMeasure_twBlockMeasIoc (-R) R
      let w : (ℝ × Fin 2) → ℝ := fun _ ↦ Real.sqrt M₀
      have hw0 : ∀ x, 0 ≤ w x := fun _ ↦ Real.sqrt_nonneg _
      have hw_sq : ∀ x y, w x * w y = M₀ := fun _ _ ↦ Real.mul_self_sqrt hM₀_nn
      have hint_w : Integrable (fun x ↦ w x * w x) (twBlockMeasIoc (-R) R) :=
        (integrable_const M₀).congr (ae_of_all _ fun x ↦ (hw_sq x x).symm)
      have hI : ∫ x, w x * w x ∂(twBlockMeasIoc (-R) R) = q := by
        simp_rw [hw_sq, integral_const, smul_eq_mul]
        rw [Measure.real, twBlockMeasIoc_univ_eq (by linarith : -R ≤ R),
          ENNReal.toReal_ofReal (by linarith)]
        dsimp only [q]; ring
      have hm := norm_measureFredholmTermC_le hK_inf_m hw0 hw0
        (fun x y ↦ (hK_sin_bd s p.2 hz x y).trans_eq (hw_sq x y).symm) hint_w m
      rw [hI] at hm
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      calc (1 : ℝ) / (m.factorial : ℝ) *
              ‖measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf m‖
          ≤ (1 / (m.factorial : ℝ)) * ((m : ℝ) ^ ((m : ℝ) / 2) * q ^ m) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = ((m : ℝ) ^ ((m : ℝ) / 2) / (m.factorial : ℝ)) * q ^ m := by ring
        _ ≤ 1 * (1 / 8 : ℝ) ^ m := by
            gcongr
            rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos m))]
            exact rpow_half_le_factorial m
        _ = (1 / 8 : ℝ) ^ m := one_mul _
    have hsum18 : Summable (fun m : ℕ ↦ (1 / 8 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_N : Summable (fun m : ℕ ↦
        (-1 : ℂ) ^ m / (m.factorial : ℂ) *
          measureFredholmTermC (twBlockMeasIoc (-R) R) K_N m) :=
      Summable.of_norm_bounded hsum18 hterm_N_bd
    have hsum_inf : Summable (fun m : ℕ ↦
        (-1 : ℂ) ^ m / (m.factorial : ℂ) *
          measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf m) :=
      Summable.of_norm_bounded hsum18 hterm_inf_bd
    rw [← hsum_N.tsum_sub hsum_inf, ← hsum_N.sub hsum_inf |>.sum_add_tsum_nat_add K_cut]
    have hhead : ‖∑ m ∈ Finset.range K_cut,
        ((-1 : ℂ) ^ m / (m.factorial : ℂ) * measureFredholmTermC (twBlockMeasIoc (-R) R) K_N m -
         (-1 : ℂ) ^ m / (m.factorial : ℂ) *
           measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf m)‖ < ε / 2 := by
      refine (norm_sum_le _ _).trans_lt ?_
      calc ∑ m ∈ Finset.range K_cut,
            ‖(-1 : ℂ) ^ m / (m.factorial : ℂ) *
                measureFredholmTermC (twBlockMeasIoc (-R) R) K_N m -
              (-1 : ℂ) ^ m / (m.factorial : ℂ) *
                measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf m‖
          ≤ ∑ m ∈ Finset.range K_cut, (4 * R) ^ m * (m : ℝ) * M₀ ^ (m - 1) * δk := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
              Complex.norm_natCast, one_div]
            have hdiff_m := norm_measureFredholmTermC_sub_le hR.le hM₀_nn hδk_pos.le
              hK_N_m hK_inf_m (hK_N_bd (n + 1) hN p.1 hu s p.2 hz) (hK_sin_bd s p.2 hz)
              hdiff_ker m
            calc (m.factorial : ℝ)⁻¹ * ‖measureFredholmTermC (twBlockMeasIoc (-R) R) K_N m -
                    measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf m‖
                ≤ (m.factorial : ℝ)⁻¹ *
                    ((4 * R) ^ m * (m.factorial : ℝ) * (m : ℝ) * M₀ ^ (m - 1) * δk) :=
                  mul_le_mul_of_nonneg_left hdiff_m (by positivity)
              _ = (4 * R) ^ m * (m : ℝ) * M₀ ^ (m - 1) * δk := by
                  have hf : (m.factorial : ℝ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
                  field_simp [hf]
        _ = (∑ m ∈ Finset.range K_cut, (4 * R) ^ m * (m : ℝ) * M₀ ^ (m - 1)) * δk := by
            rw [Finset.sum_mul]
        _ < A_sum * δk := by
            gcongr
            dsimp only [A_sum]; linarith
        _ = ε / 2 := by
            dsimp only [δk]
            field_simp [hA_pos.ne']
    have htail : ‖∑' m : ℕ,
        ((-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
            measureFredholmTermC (twBlockMeasIoc (-R) R) K_N (m + K_cut) -
         (-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
            measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf (m + K_cut))‖ < ε / 2 := by
      let dTerm : ℕ → ℂ := fun m ↦
        (-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
            measureFredholmTermC (twBlockMeasIoc (-R) R) K_N (m + K_cut) -
          (-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
            measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf (m + K_cut)
      change ‖∑' m : ℕ, dTerm m‖ < ε / 2
      have hinj : Function.Injective (fun m : ℕ ↦ m + K_cut) :=
        fun _ _ h ↦ Nat.add_right_cancel h
      have hsum_tail : Summable dTerm :=
        (hsum_N.sub hsum_inf).comp_injective hinj
      have hsum_bd : Summable (fun m : ℕ ↦ 2 * (1 / 8 : ℝ) ^ (m + K_cut)) := by
        simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using
          hsum18.mul_left (2 * (1 / 8 : ℝ) ^ K_cut)
      have hnorm_le : ‖∑' m : ℕ, dTerm m‖ ≤ ∑' m : ℕ, ‖dTerm m‖ :=
        norm_tsum_le_tsum_norm hsum_tail.norm
      have htsum_le :
          ∑' m : ℕ, ‖dTerm m‖ ≤ ∑' m : ℕ, (2 * (1 / 8 : ℝ) ^ (m + K_cut)) := by
        refine hsum_tail.norm.tsum_le_tsum (fun m ↦ ?_) hsum_bd
        dsimp only [dTerm]
        calc ‖(-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
                measureFredholmTermC (twBlockMeasIoc (-R) R) K_N (m + K_cut) -
              (-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
                measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf (m + K_cut)‖
            ≤ ‖(-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
                  measureFredholmTermC (twBlockMeasIoc (-R) R) K_N (m + K_cut)‖ +
              ‖(-1 : ℂ) ^ (m + K_cut) / ((m + K_cut).factorial : ℂ) *
                  measureFredholmTermC (twBlockMeasIoc (-R) R) K_inf (m + K_cut)‖ :=
              norm_sub_le _ _
          _ ≤ (1 / 8 : ℝ) ^ (m + K_cut) + (1 / 8 : ℝ) ^ (m + K_cut) :=
              add_le_add (hterm_N_bd _) (hterm_inf_bd _)
          _ = 2 * (1 / 8 : ℝ) ^ (m + K_cut) := by ring
      calc ‖∑' m : ℕ, dTerm m‖
          ≤ ∑' m : ℕ, (2 * (1 / 8 : ℝ) ^ (m + K_cut)) := hnorm_le.trans htsum_le
        _ = 2 * ∑' m : ℕ, (1 / 8 : ℝ) ^ (m + K_cut) := tsum_mul_left
        _ < ε / 2 := htail_le
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hhead htail
      _ = ε := add_halves ε

/-! ### Part 2: Analytic generating-function limit and uniform tensor convergence -/

/-- Limiting analytic generating function built from `sineFredholmC` on `Metric.ball 0 r₀`. -/
def goeGenAvgLimitZ (k : ℕ) (R : ℝ) (φ : Fin k → ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool,
    (rademacherSign s : ℂ) *
      Complex.exp ((1 / 2 : ℂ) * Complex.log (sineFredholmC k R φ s z))

private lemma tendstoUniformlyOn_goe_empiricalCorrelationSum_tensor_aux
    {k : ℕ} {a₀ b₀ R : ℝ}
    (ha₀ : -2 < a₀) (hb₀ : b₀ < 2) (hR : 0 < R)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    (hφ_supp : ∀ r x, x ∉ Ioo (-R) R → φ r x = 0) :
    TendstoUniformlyOn
      (fun n u ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
        (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u)
        (fun x ↦ ∏ r : Fin k, φ r (x r)) ∂(gaussianMatrixMeasure (n + 1)))
      (fun _ ↦ (((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgLimitZ k R φ) 0).re)
      atTop (Icc a₀ b₀) := by
  have hM_ex : ∀ r : Fin k, ∃ M : ℝ, ∀ x, |φ r x| ≤ M := fun r ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (hφ r).continuousOn
    refine ⟨max M 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (-R) R
    · have hMx : |φ r x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
      exact hMx.trans (le_max_left _ _)
    · have h0 : φ r x = 0 := hφ_supp r x fun hIoo ↦ hx (Ioo_subset_Icc_self hIoo)
      simp [h0]
  choose M hφ_bd using hM_ex
  obtain ⟨r₀, hr₀_pos, hr₀_le, hFN_bd, hFinf_bd, hF_unif⟩ :=
    tendstoUniformlyOn_rademacherFredholmC ha₀ hb₀ hR hφ hφ_bd
  let gLog : ℂ → ℂ := fun w ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log w)
  have hgLog_uc : UniformContinuousOn gLog (Metric.closedBall (1 : ℂ) (1 / 2)) := by
    refine (isCompact_closedBall (1 : ℂ) (1 / 2)).uniformContinuousOn_of_continuous ?_
    refine ContinuousOn.cexp (continuousOn_const.mul ?_)
    intro w hw
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hre : |w.re - 1| ≤ ‖w - 1‖ := by simpa using Complex.abs_re_le_norm (w - 1)
      have hw' : ‖w - 1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      linarith [(abs_le.mp (hre.trans hw')).1]
    exact (continuousAt_clog hw_slit).continuousWithinAt
  have hdiff_lim : DifferentiableOn ℂ (goeGenAvgLimitZ k R φ) (Metric.ball 0 r₀) := by
    rw [show goeGenAvgLimitZ k R φ = fun z ↦ (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool,
        (rademacherSign s : ℂ) * gLog (sineFredholmC k R φ s z) from rfl]
    refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun s _ ↦
      DifferentiableOn.const_mul ?_ _) _
    intro z hz
    have hF_diff : DifferentiableWithinAt ℂ (sineFredholmC k R φ s) (Metric.ball 0 r₀) z :=
      (differentiableOn_sineFredholmC hR hφ hφ_bd s).mono (Metric.ball_subset_ball hr₀_le) z hz
    have hF_slit : sineFredholmC k R φ s z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hre : |(sineFredholmC k R φ s z).re - 1| ≤ ‖sineFredholmC k R φ s z - 1‖ := by
        simpa using Complex.abs_re_le_norm (sineFredholmC k R φ s z - 1)
      linarith [(abs_lt.mp (hre.trans_lt (hFinf_bd s z hz))).1]
    have hlog_diff : DifferentiableAt ℂ gLog (sineFredholmC k R φ s z) :=
      ((Complex.hasDerivAt_log hF_slit).differentiableAt.const_mul (1 / 2 : ℂ)).cexp
    exact hlog_diff.comp_differentiableWithinAt z hF_diff
  have hunif_G : TendstoUniformlyOn
      (fun n (p : ℝ × ℂ) ↦ goeGenAvgZ (n + 1) k p.1 φ p.2)
      (fun p : ℝ × ℂ ↦ goeGenAvgLimitZ k R φ p.2)
      atTop (Icc a₀ b₀ ×ˢ Metric.sphere 0 (r₀ / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set nBool : ℝ := (Fintype.card (Fin k → Bool) : ℝ)
    have hnBool_pos : 0 < nBool := Nat.cast_pos.mpr Fintype.card_pos
    set η : ℝ := ε / nBool
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hgLog_uc η hη_pos
    have hF_all : ∀ s : Fin k → Bool, ∀ᶠ n in atTop,
        ∀ p ∈ Icc a₀ b₀ ×ˢ Metric.closedBall (0 : ℂ) r₀,
          dist (sineFredholmC k R φ s p.2) (rademacherFredholmC (n + 1) k p.1 R φ s p.2) < δ :=
      fun s ↦ Metric.tendstoUniformlyOn_iff.mp (hF_unif s) δ hδ_pos
    have hF_fin : ∀ᶠ n in atTop, ∀ s : Fin k → Bool,
        ∀ p ∈ Icc a₀ b₀ ×ˢ Metric.closedBall (0 : ℂ) r₀,
          dist (sineFredholmC k R φ s p.2) (rademacherFredholmC (n + 1) k p.1 R φ s p.2) < δ :=
      Filter.eventually_all.mpr hF_all
    filter_upwards [hF_fin] with n hn p hp
    rcases hp with ⟨hu, hz⟩
    have hz_ball : p.2 ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right, hz]
      linarith
    have hz_cball : p.2 ∈ Metric.closedBall (0 : ℂ) r₀ :=
      Metric.ball_subset_closedBall hz_ball
    have hG_eq : goeGenAvgZ (n + 1) k p.1 φ p.2 =
        (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool,
          (rademacherSign s : ℂ) * gLog (rademacherFredholmC (n + 1) k p.1 R φ s p.2) := by
      rw [goeGenAvgZ_def]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [goeGenZ_eq_exp_half_log_of_norm_sub_one_lt (Nat.succ_pos n) ha₀ hb₀ hu hR hφ hφ_bd
        hφ_supp s hr₀_pos hr₀_le (fun w hw ↦ hFN_bd (n + 1) (Nat.succ_pos n) p.1 hu s w hw)
        p.2 hz_ball]
    rw [dist_comm, hG_eq, goeGenAvgLimitZ, dist_eq_norm, ← mul_sub, norm_mul]
    have hhalf_le : ‖(2 : ℂ)⁻¹ ^ k‖ ≤ 1 := by
      rw [norm_pow, norm_inv, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      exact pow_le_one₀ (by positivity) (by norm_num)
    rw [← Finset.sum_sub_distrib]
    calc ‖(2 : ℂ)⁻¹ ^ k‖ * ‖∑ s : Fin k → Bool,
          ((rademacherSign s : ℂ) * gLog (rademacherFredholmC (n + 1) k p.1 R φ s p.2) -
           (rademacherSign s : ℂ) * gLog (sineFredholmC k R φ s p.2))‖
        ≤ 1 * ∑ s : Fin k → Bool,
            ‖(rademacherSign s : ℂ) *
              (gLog (rademacherFredholmC (n + 1) k p.1 R φ s p.2) -
               gLog (sineFredholmC k R φ s p.2))‖ := by
          gcongr
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [mul_sub]
      _ < 1 * ∑ _s : Fin k → Bool, η := by
          rw [one_mul, one_mul]
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hrad : |rademacherSign s| = 1 := by
            rw [rademacherSign_def]
            have : ∀ r : Fin k, |rademacherBit (s r)| = 1 := fun r ↦ by
              rw [rademacherBit_def]; cases s r <;> norm_num
            rw [Finset.abs_prod]
            exact Finset.prod_eq_one fun r _ ↦ this r
          rw [hrad, one_mul]
          have hm1 : rademacherFredholmC (n + 1) k p.1 R φ s p.2 ∈
              Metric.closedBall (1 : ℂ) (1 / 2) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact (hFN_bd (n + 1) (Nat.succ_pos n) p.1 hu s p.2 hz_ball).le
          have hm2 : sineFredholmC k R φ s p.2 ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact (hFinf_bd s p.2 hz_ball).le
          have hdist : dist (rademacherFredholmC (n + 1) k p.1 R φ s p.2)
              (sineFredholmC k R φ s p.2) < δ := by
            rw [dist_comm]
            exact hn s p ⟨hu, hz_cball⟩
          simpa [dist_eq_norm] using hδ_uc _ hm1 _ hm2 hdist
      _ = ε := by
          rw [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [η, nBool]
          field_simp [hnBool_pos.ne']
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  set ε₁ : ℝ := (ε / 2) * r₁ ^ k
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif_G) ε₁ hε₁_pos)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn u hu ↦ ?_⟩
  have hid := inv_factorial_mul_iteratedDeriv_goeGenAvgZ (N := n + 1) k u hφ hφ_bd
  have hid_re : ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
      (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u)
      (fun x ↦ ∏ r : Fin k, φ r (x r)) ∂(gaussianMatrixMeasure (n + 1)) =
      (((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgZ (n + 1) k u φ) 0).re := by
    have := congrArg Complex.re hid
    simpa using this.symm
  rw [dist_comm, Real.dist_eq, hid_re, ← Complex.sub_re]
  have hdiff_G_N : Differentiable ℂ (goeGenAvgZ (n + 1) k u φ) := by
    rw [show goeGenAvgZ (n + 1) k u φ = fun z ↦ (2 : ℂ)⁻¹ ^ k * ∑ s : Fin k → Bool,
        (rademacherSign s : ℂ) * goeGenZ (n + 1) k u φ s z from rfl]
    exact Differentiable.const_mul (Differentiable.fun_sum fun s _ ↦
      Differentiable.const_mul (differentiable_goeGenZ (n + 1) k u hφ hφ_bd s) _) _
  have hcball_sub : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r₀ :=
    Metric.closedBall_subset_ball (by dsimp only [r₁]; linarith)
  have hdiff_sub : DiffContOnCl ℂ
      (fun z ↦ goeGenAvgZ (n + 1) k u φ z - goeGenAvgLimitZ k R φ z) (Metric.ball 0 r₁) := by
    have hD := hdiff_G_N.differentiableOn.sub
      (hdiff_lim.mono (Metric.ball_subset_ball (show r₁ ≤ r₀ from div_le_self hr₀_pos.le
        (by norm_num))))
    have hC := (hdiff_G_N.continuous.continuousOn.sub
      (hdiff_lim.continuousOn.mono hcball_sub))
    refine ⟨hD, ?_⟩
    rwa [closure_ball (0 : ℂ) hr₁_pos.ne']
  have hsphere_bd : ∀ z ∈ Metric.sphere (0 : ℂ) r₁,
      ‖goeGenAvgZ (n + 1) k u φ z - goeGenAvgLimitZ k R φ z‖ ≤ ε₁ := fun z hz ↦ by
    have hmem : (u, z) ∈ Icc a₀ b₀ ×ˢ Metric.sphere (0 : ℂ) r₁ := ⟨hu, hz⟩
    have := hN₀ n hn (u, z) hmem
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr₁_pos
    hdiff_sub hsphere_bd
  have hcd_N : ContDiffAt ℂ k (goeGenAvgZ (n + 1) k u φ) 0 :=
    ((hdiff_G_N.differentiableOn.analyticOnNhd isOpen_univ 0 trivial)).contDiffAt
  have hcd_lim : ContDiffAt ℂ k (goeGenAvgLimitZ k R φ) 0 :=
    ((hdiff_lim.analyticOnNhd Metric.isOpen_ball 0
      (Metric.mem_ball_self hr₀_pos))).contDiffAt
  change ‖iteratedDeriv k (goeGenAvgZ (n + 1) k u φ - goeGenAvgLimitZ k R φ) 0‖ ≤ _
    at hcauchy
  rw [iteratedDeriv_sub hcd_N hcd_lim] at hcauchy
  have hmul_sub :
      ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgZ (n + 1) k u φ) 0 -
      ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgLimitZ k R φ) 0 =
      ((k.factorial : ℝ)⁻¹ : ℂ) *
        (iteratedDeriv k (goeGenAvgZ (n + 1) k u φ) 0 -
          iteratedDeriv k (goeGenAvgLimitZ k R φ) 0) := by ring
  calc |((((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgZ (n + 1) k u φ) 0 -
          ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgLimitZ k R φ) 0)).re|
      ≤ ‖((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgZ (n + 1) k u φ) 0 -
          ((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgLimitZ k R φ) 0‖ :=
        Complex.abs_re_le_norm _
    _ = (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (goeGenAvgZ (n + 1) k u φ) 0 -
          iteratedDeriv k (goeGenAvgLimitZ k R φ) 0‖ := by
        rw [hmul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
    _ ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * ε₁ / r₁ ^ k) := by
        gcongr
    _ = ε / 2 := by
        dsimp only [ε₁]
        have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hrk : r₁ ^ k ≠ 0 := pow_ne_zero k hr₁_pos.ne'
        field_simp [hf, hrk]
    _ < ε := half_lt_self hε

/-- Uniform convergence of expected GOE `k`-point correlations for any compactly supported
continuous tensor product, uniformly on every compact bulk interval `Icc a₀ b₀ ⊂ (-2, 2)`,
to a limit independent of `u`. -/
theorem tendstoUniformlyOn_goe_empiricalCorrelationSum_tensor {k : ℕ}
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ r, Continuous (φ r))
    (hφ_supp : ∀ r, HasCompactSupport (φ r)) :
    ∃ L : ℝ, ∀ a₀ b₀ : ℝ, -2 < a₀ → b₀ < 2 →
      TendstoUniformlyOn
        (fun n u ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u)
          (fun x ↦ ∏ r : Fin k, φ r (x r)) ∂(gaussianMatrixMeasure (n + 1)))
        (fun _ ↦ L) atTop (Icc a₀ b₀) := by
  have hR_ex : ∀ r : Fin k, ∃ R : ℝ, 0 < R ∧ ∀ x, x ∉ Ioo (-R) R → φ r x = 0 :=
    fun r ↦ by
    obtain ⟨R₀, hR₀⟩ := (hφ_supp r).isBounded.subset_closedBall 0
    refine ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun x hx ↦ ?_⟩
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport (φ r) hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    apply hx
    have hR0' : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
    exact ⟨by linarith [(abs_le.mp hmem).1], by linarith [(abs_le.mp hmem).2]⟩
  choose R_fn hR_pos hR_supp using hR_ex
  set R : ℝ := 1 + ∑ r : Fin k, R_fn r
  have hR : 0 < R := by
    have : 0 ≤ ∑ r : Fin k, R_fn r := Finset.sum_nonneg fun r _ ↦ (hR_pos r).le
    linarith
  have hsupp_R : ∀ r x, x ∉ Ioo (-R) R → φ r x = 0 := fun r x hx ↦ by
    apply hR_supp r x
    intro hIoo
    apply hx
    have hle : R_fn r ≤ R := by
      have : R_fn r ≤ ∑ s : Fin k, R_fn s :=
        Finset.single_le_sum (fun s _ ↦ (hR_pos s).le) (Finset.mem_univ r)
      linarith
    exact ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩
  refine ⟨(((k.factorial : ℝ)⁻¹ : ℂ) * iteratedDeriv k (goeGenAvgLimitZ k R φ) 0).re,
    fun a₀ b₀ ha₀ hb₀ ↦
      tendstoUniformlyOn_goe_empiricalCorrelationSum_tensor_aux ha₀ hb₀ hR hφ hsupp_R⟩

private lemma measurable_gaussianEnsemble_one (N : ℕ) :
    ∀ i j : Fin N, Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g i j := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_eq_one _ rfl i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_eq_one _ rfl hji]; fun_prop

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Part 3: Stone--Weierstrass upgrade to arbitrary `O ∈ C_c(ℝ^k)` -/

/-- Uniform bulk convergence of expected GOE `k`-point empirical correlation sums for any
continuous compactly supported observable `O ∈ C_c(ℝ^k)`, uniformly over every compact bulk
interval `Icc a₀ b₀ ⊂ (-2, 2)`, to a limit `L` independent of `u`. -/
theorem tendstoUniformlyOn_goe_empiricalCorrelationSum {k : ℕ}
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    ∃ L : ℝ, ∀ a₀ b₀ : ℝ, -2 < a₀ → b₀ < 2 →
      TendstoUniformlyOn
        (fun n u ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) O
          ∂(gaussianMatrixMeasure (n + 1)))
        (fun _ ↦ L) atTop (Icc a₀ b₀) := by
  obtain ⟨χ, hχ_cont, hχ_supp, hχ_nonneg, hSW⟩ :=
    exists_bump_and_tensorSum_approx hO_cont hO_supp
  let χProd : (Fin k → ℝ) → ℝ := fun x ↦ ∏ r : Fin k, χ (x r)
  have hχProd_cont : Continuous χProd :=
    continuous_finsetProd Finset.univ fun r _ ↦ hχ_cont.comp (continuous_apply r)
  have hχProd_supp : HasCompactSupport χProd := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin k ↦ hχ_supp.isCompact) fun x hx r _ ↦ ?_
    exact subset_tsupport χ fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
  obtain ⟨Iχ, hIχ⟩ :=
    tendstoUniformlyOn_goe_empiricalCorrelationSum_tensor (φ := fun _ : Fin k ↦ χ)
      (fun _ ↦ hχ_cont) (fun _ ↦ hχ_supp)
  have hIχ_nonneg : 0 ≤ Iχ := by
    have h0_tend := (hIχ (-1) 1 (by norm_num) (by norm_num)).tendsto_at
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1) 1)
    refine ge_of_tendsto h0_tend (Eventually.of_forall fun n ↦ integral_nonneg fun g ↦ ?_)
    rw [empiricalCorrelationSum_def]
    exact Finset.sum_nonneg fun f _ ↦ Finset.prod_nonneg fun r _ ↦ hχ_nonneg _
  let F : ℕ → ℝ → ℝ := fun n u ↦
    ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
      (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) O
      ∂(gaussianMatrixMeasure (n + 1))
  have h_approx_unif : ∀ (a₀ b₀ : ℝ), -2 < a₀ → b₀ < 2 → ∀ (ε : ℝ), 0 < ε →
      ∃ L_PL : ℝ, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ u ∈ Icc a₀ b₀,
        |F n u - L_PL| < ε := by
    intro a₀ b₀ ha₀ hb₀ ε hε
    set δ : ℝ := ε / (3 * (Iχ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨L_list, hL_prop, hL_bound⟩ := hSW hδ
    let m : ℕ := L_list.length
    let c : Fin m → ℝ := fun i ↦ (L_list[i]).1
    let ψ : Fin m → Fin k → ℝ → ℝ := fun i ↦ (L_list[i]).2
    have hψ_cont : ∀ i r, Continuous (ψ i r) :=
      fun i r ↦ (hL_prop L_list[i] (List.getElem_mem _) r).1
    have hψ_supp : ∀ i r, HasCompactSupport (ψ i r) :=
      fun i r ↦ (hL_prop L_list[i] (List.getElem_mem _) r).2
    let PL : (Fin k → ℝ) → ℝ := fun x ↦ ∑ i : Fin m, c i * ∏ r : Fin k, ψ i r (x r)
    have hPL_eq : ∀ x, PL x = (L_list.map fun t ↦ t.1 * ∏ r : Fin k, t.2 r (x r)).sum := by
      intro x
      clear hL_bound hSW hL_prop hψ_cont hψ_supp
      dsimp only [PL, c, ψ, m]
      induction L_list with
      | nil => simp
      | cons a L' ih =>
        simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
        exact congrArg (_ + ·) ih
    have hPL_cont : Continuous PL :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
        (continuous_finsetProd Finset.univ fun r _ ↦ (hψ_cont i r).comp (continuous_apply r))
    have hterm_cont :
        ∀ i : Fin m, Continuous (fun x : Fin k → ℝ ↦ ∏ r : Fin k, ψ i r (x r)) :=
      fun i ↦
        continuous_finsetProd Finset.univ fun r _ ↦ (hψ_cont i r).comp (continuous_apply r)
    have hterm_supp : ∀ i : Fin m,
        HasCompactSupport (fun x : Fin k → ℝ ↦ ∏ r : Fin k, ψ i r (x r)) := fun i ↦ by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun r ↦ (hψ_supp i r).isCompact) fun x hx r _ ↦ ?_
      exact subset_tsupport (ψ i r) fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    have hPL_supp : HasCompactSupport PL := by
      refine HasCompactSupport.of_support_subset_isCompact
        (Finset.univ.isCompact_biUnion fun i _ ↦
          ((hterm_supp i).mul_left (f := fun _ ↦ c i)).isCompact)
        fun x hx ↦ ?_
      have hne : ∃ i ∈ (Finset.univ : Finset (Fin m)),
          c i * ∏ r : Fin k, ψ i r (x r) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (Finset.sum_eq_zero hall)
      obtain ⟨i, hi, hci⟩ := hne
      exact Set.mem_biUnion hi (subset_tsupport _ hci)
    let Sterm : Fin m → ℕ → ℝ → ℝ := fun i n u ↦
      ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
        (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u)
        (fun x ↦ ∏ r : Fin k, ψ i r (x r)) ∂(gaussianMatrixMeasure (n + 1))
    have hterm_lim : ∀ i : Fin m, ∃ Li : ℝ, ∀ a b : ℝ, -2 < a → b < 2 →
        TendstoUniformlyOn (Sterm i) (fun _ ↦ Li) atTop (Icc a b) := fun i ↦
      tendstoUniformlyOn_goe_empiricalCorrelationSum_tensor (φ := ψ i) (hψ_cont i) (hψ_supp i)
    choose Li hLi using hterm_lim
    let L_PL : ℝ := ∑ i : Fin m, c i * Li i
    have hS_lin : ∀ n : ℕ, ∀ u : ℝ,
        (∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL
          ∂(gaussianMatrixMeasure (n + 1))) = ∑ i : Fin m, c i * Sterm i n u := by
      intro n u
      have hdet : ∀ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL =
          ∑ i : Fin m, c i * empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
            (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u)
            (fun x ↦ ∏ r : Fin k, ψ i r (x r)) := fun g ↦ by
        simp only [empiricalCorrelationSum_def, PL, Finset.mul_sum]
        rw [Finset.sum_comm]
      simp_rw [hdet]
      rw [integral_finset_sum_real _ fun i _ ↦
        (integrable_empiricalCorrelationSum (P := gaussianMatrixMeasure (n + 1))
          (isHermitian_gaussianEnsemble 1 (n + 1)) (measurable_gaussianEnsemble_one (n + 1))
          k u (stdSemicircleDensity u) (hterm_cont i) (hterm_supp i)).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    have hPL_ev : ∀ᶠ n in atTop, ∀ u ∈ Icc a₀ b₀,
        |∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
            (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL
            ∂(gaussianMatrixMeasure (n + 1)) - L_PL| < ε / 2 := by
      have heach : ∀ i : Fin m, ∀ᶠ n in atTop, ∀ u ∈ Icc a₀ b₀,
          |c i * Sterm i n u - c i * Li i| < (ε / 2) / ((m : ℝ) + 1) := by
        intro i
        by_cases hci : c i = 0
        · refine Eventually.of_forall fun _ _ _ ↦ ?_
          simp only [hci, zero_mul, sub_self, abs_zero]
          positivity
        · have hci_pos : 0 < |c i| := abs_pos.mpr hci
          have hev := Metric.tendstoUniformlyOn_iff.mp (hLi i a₀ b₀ ha₀ hb₀)
            (((ε / 2) / ((m : ℝ) + 1)) / |c i|) (div_pos (by positivity) hci_pos)
          filter_upwards [hev] with n hn u hu
          rw [← mul_sub, abs_mul]
          have hlt := hn u hu
          rw [Real.dist_eq, abs_sub_comm] at hlt
          calc |c i| * |Sterm i n u - Li i|
              < |c i| * (((ε / 2) / ((m : ℝ) + 1)) / |c i|) :=
                mul_lt_mul_of_pos_left hlt hci_pos
            _ = (ε / 2) / ((m : ℝ) + 1) := mul_div_cancel₀ _ (abs_ne_zero.mpr hci)
      filter_upwards [Filter.eventually_all.mpr heach] with n hn u hu
      rw [hS_lin n u]
      dsimp only [L_PL]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin m, (c i * Sterm i n u - c i * Li i)|
          ≤ ∑ i : Fin m, |c i * Sterm i n u - c i * Li i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, ((ε / 2) / ((m : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ ↦ (hn i u hu).le
        _ = (m : ℝ) * ((ε / 2) / ((m : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ < ε / 2 := by
            have hm1 : (m : ℝ) / ((m : ℝ) + 1) < 1 :=
              (div_lt_one (by positivity)).mpr (by linarith)
            calc (m : ℝ) * ((ε / 2) / ((m : ℝ) + 1)) =
                  (ε / 2) * ((m : ℝ) / ((m : ℝ) + 1)) := by
                  ring
              _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hm1 (by positivity)
              _ = ε / 2 := mul_one _
    have hχ_ev : ∀ᶠ n in atTop, ∀ u ∈ Icc a₀ b₀,
        ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) χProd
          ∂(gaussianMatrixMeasure (n + 1)) ≤ Iχ + 1 := by
      have hev := Metric.tendstoUniformlyOn_iff.mp (hIχ a₀ b₀ ha₀ hb₀) 1 zero_lt_one
      filter_upwards [hev] with n hn u hu
      have hlt := hn u hu
      rw [Real.dist_eq, abs_sub_comm] at hlt
      linarith [(abs_lt.mp hlt).2]
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hPL_ev.and hχ_ev)
    refine ⟨L_PL, N₁, fun n hn u hu ↦ ?_⟩
    obtain ⟨hPL_bd, hχ_bd⟩ := hN₁ n hn
    have hO_int := integrable_empiricalCorrelationSum (P := gaussianMatrixMeasure (n + 1))
      (isHermitian_gaussianEnsemble 1 (n + 1)) (measurable_gaussianEnsemble_one (n + 1))
      k u (stdSemicircleDensity u) hO_cont hO_supp
    have hPL_int := integrable_empiricalCorrelationSum (P := gaussianMatrixMeasure (n + 1))
      (isHermitian_gaussianEnsemble 1 (n + 1)) (measurable_gaussianEnsemble_one (n + 1))
      k u (stdSemicircleDensity u) hPL_cont hPL_supp
    have hχ_int := integrable_empiricalCorrelationSum (P := gaussianMatrixMeasure (n + 1))
      (isHermitian_gaussianEnsemble 1 (n + 1)) (measurable_gaussianEnsemble_one (n + 1))
      k u (stdSemicircleDensity u) hχProd_cont hχProd_supp
    have hdiff_bd : |F n u - ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
        (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL
        ∂(gaussianMatrixMeasure (n + 1))| ≤ ε / 3 := by
      dsimp only [F]
      rw [← integral_sub hO_int hPL_int]
      calc |∫ g, (empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
              (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) O -
              empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
              (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL)
              ∂(gaussianMatrixMeasure (n + 1))|
          ≤ ∫ g, |empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
              (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) O -
              empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
              (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL|
              ∂(gaussianMatrixMeasure (n + 1)) := abs_integral_le_integral_abs
        _ ≤ ∫ g, δ * empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
              (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) χProd
              ∂(gaussianMatrixMeasure (n + 1)) := by
            refine integral_mono (hO_int.sub hPL_int).abs (hχ_int.const_mul δ) fun g ↦ ?_
            simp_rw [empiricalCorrelationSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
            rw [hPL_eq]
            exact hL_bound _
        _ = δ * ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
              (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) χProd
              ∂(gaussianMatrixMeasure (n + 1)) := integral_const_mul _ _
        _ ≤ δ * (Iχ + 1) := mul_le_mul_of_nonneg_left (hχ_bd u hu) hδ.le
        _ = ε / 3 := by
            dsimp only [δ]
            have hden : Iχ + 1 ≠ 0 := by positivity
            field_simp [hden]
    calc |F n u - L_PL|
        ≤ |F n u - ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
            (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL
            ∂(gaussianMatrixMeasure (n + 1))| +
          |∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
            (isHermitian_gaussianEnsemble 1 (n + 1) g) k u (stdSemicircleDensity u) PL
            ∂(gaussianMatrixMeasure (n + 1)) - L_PL| := abs_sub_le _ _ _
      _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt hdiff_bd (hPL_bd u hu)
      _ < ε := by linarith
  have hcauchy0 : CauchySeq (fun n ↦ F n 0) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨L_PL, N₁, hN₁⟩ :=
      h_approx_unif (-1) 1 (by norm_num) (by norm_num) (ε / 2) (by positivity)
    refine ⟨N₁, fun m hm n hn ↦ ?_⟩
    have hm' := hN₁ m hm 0 ⟨by norm_num, by norm_num⟩
    have hn' := hN₁ n hn 0 ⟨by norm_num, by norm_num⟩
    rw [Real.dist_eq]
    calc |F m 0 - F n 0| ≤ |F m 0 - L_PL| + |L_PL - F n 0| := abs_sub_le _ _ _
      _ = |F m 0 - L_PL| + |F n 0 - L_PL| := by rw [abs_sub_comm L_PL]
      _ < ε / 2 + ε / 2 := add_lt_add hm' hn'
      _ = ε := add_halves ε
  obtain ⟨L, hL0⟩ := cauchySeq_tendsto_of_complete hcauchy0
  refine ⟨L, fun a₀ b₀ ha₀ hb₀ ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set a' : ℝ := min a₀ 0
  set b' : ℝ := max b₀ 0
  have ha' : -2 < a' := lt_min ha₀ (by norm_num)
  have hb' : b' < 2 := max_lt hb₀ (by norm_num)
  have h0_mem : (0 : ℝ) ∈ Icc a' b' := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨L_PL, N₁, hN₁⟩ := h_approx_unif a' b' ha' hb' (ε / 3) (by positivity)
  have hL0' : |L - L_PL| ≤ ε / 3 := by
    have h_tend : Tendsto (fun n ↦ |F n 0 - L_PL|) atTop (nhds |L - L_PL|) :=
      (hL0.sub_const L_PL).abs
    refine le_of_tendsto h_tend ?_
    filter_upwards [eventually_ge_atTop N₁] with n hn
    exact (hN₁ n hn 0 h0_mem).le
  refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn u hu ↦ ?_⟩
  have hu' : u ∈ Icc a' b' :=
    ⟨(min_le_left a₀ 0).trans hu.1, hu.2.trans (le_max_left b₀ 0)⟩
  rw [dist_comm, Real.dist_eq]
  calc |F n u - L| ≤ |F n u - L_PL| + |L_PL - L| := abs_sub_le _ _ _
    _ = |F n u - L_PL| + |L - L_PL| := by rw [abs_sub_comm L_PL]
    _ < ε / 3 + ε / 3 := add_lt_add_of_lt_of_le (hN₁ n hn u hu') hL0'
    _ < ε := by linarith

/-- Fixed-energy specialization of `tendstoUniformlyOn_goe_empiricalCorrelationSum`. -/
theorem tendsto_goe_empiricalCorrelationSum {k : ℕ}
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    ∃ L : ℝ, ∀ {E : ℝ}, E ∈ Ioo (-2 : ℝ) 2 →
      Tendsto
        (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 1 (n + 1) g)
          (isHermitian_gaussianEnsemble 1 (n + 1) g) k E (stdSemicircleDensity E) O
          ∂(gaussianMatrixMeasure (n + 1)))
        atTop (nhds L) := by
  obtain ⟨L, hL⟩ := tendstoUniformlyOn_goe_empiricalCorrelationSum hO_cont hO_supp
  refine ⟨L, fun {E} hE ↦ ?_⟩
  exact (hL E E hE.1 hE.2).tendsto_at ⟨le_rfl, le_rfl⟩

end ProbabilityTheory

end
