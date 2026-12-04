module

public import PaperLib.InformationTheory.KullbackLeibler.BinaryProductSDPI.Measure
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments

/-!
# Binary Product Strong Data-Processing Inequality

This module establishes the finite-hypercube mixture mutual information formula
`InformationTheory.mutualInfo_compProd_signBiasPi` and proves, under standard Lean axioms, the
strong data-processing inequality (SDPI) for `InformationTheory.signBiasPi` over an arbitrary
measurable output space `Ω`, in both Pearson `χ²` and Kullback–Leibler divergence forms, together
with finite-alphabet (`b`-bit) communication constraints and `ε`-local differential privacy bounds.

## Main declarations

* `InformationTheory.boolSignVec`, `InformationTheory.signBiasPi_boolSignVec`,
  `InformationTheory.signBiasPi_eq_sum_dirac`, `InformationTheory.comp_signBiasPi_eq_sum`.
* `InformationTheory.mutualInfo_compProd_signBiasPi`,
  `InformationTheory.mutualInfo_compProd_signBiasPi_ne_top`.
* `InformationTheory.sum_chiSqDiv_comp_signBiasPi_flip_le`,
  `InformationTheory.sum_toReal_chiSqDiv_comp_signBiasPi_flip_le`,
  `InformationTheory.sum_klDiv_comp_signBiasPi_flip_le`,
  `InformationTheory.sum_toReal_klDiv_comp_signBiasPi_flip_le`.
* `InformationTheory.mutualInfo_compProd_signBiasPi_le_log_card`,
  `InformationTheory.sum_klDiv_comp_signBiasPi_flip_le_log_card`,
  `InformationTheory.sum_klDiv_comp_signBiasPi_flip_le_mul_log_two`.
* `InformationTheory.mutualInfo_compProd_signBiasPi_le_of_ratio_le`,
  `InformationTheory.sum_klDiv_comp_signBiasPi_flip_le_of_ratio_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

section SDPI

private lemma one_add_mul_boolSign_pos {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    0 < 1 + δ * boolSign b := by
  have h := abs_lt.1 hδ
  cases b <;> simp only [boolSign_true, boolSign_false, mul_one, mul_neg] <;> linarith

private lemma one_sub_mul_boolSign_pos {δ : ℝ} (hδ : |δ| < 1) (b : Bool) :
    0 < 1 - δ * boolSign b := by
  have h := abs_lt.1 hδ
  cases b <;> simp only [boolSign_true, boolSign_false, mul_one, mul_neg] <;> linarith

private lemma rnDeriv_ae_le_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν) fun s _ _ ↦
    (Measure.setLIntegral_rnDeriv_le s).trans ((h s).trans_eq (by
      rw [smul_apply, smul_eq_mul, setLIntegral_const]))

private lemma rnDeriv_ae_ge_of_smul_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) {c : ℝ≥0∞} (h : c • ν ≤ μ) :
    (fun _ ↦ c) ≤ᵐ[ν] μ.rnDeriv ν :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s _ _ ↦ by
    calc ∫⁻ _ in s, c ∂ν = (c • ν) s := by rw [smul_apply, smul_eq_mul, setLIntegral_const]
      _ ≤ μ s := h s
      _ = ∫⁻ x in s, μ.rnDeriv ν x ∂ν := (Measure.setLIntegral_rnDeriv hμν s).symm

private lemma absolutelyContinuous_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {c : ℝ≥0∞} (h : μ ≤ c • ν) : μ ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hsle := h s; rw [smul_apply, hs, smul_eq_mul, mul_zero] at hsle
    exact nonpos_iff_eq_zero.1 hsle

/-- Canonical injection from Boolean hypercube vectors `Fin d → Bool` to `{-1, 1}^d`. -/
def boolSignVec {d : ℕ} (σ : Fin d → Bool) : Fin d → ℝ := fun j ↦ boolSign (σ j)

/-- Definitional unfolding of `InformationTheory.boolSignVec`. -/
lemma boolSignVec_def {d : ℕ} (σ : Fin d → Bool) :
    boolSignVec σ = fun j ↦ boolSign (σ j) := rfl

/-- `boolSignVec : (Fin d → Bool) → (Fin d → ℝ)` is injective. -/
lemma boolSignVec_injective {d : ℕ} : Function.Injective (boolSignVec (d := d)) := by
  intro σ τ h; ext j; exact boolSign_injective (congrFun h j)

/-- Exact singleton mass of `boolSignVec σ` under `signBiasPi d δ u`. -/
theorem signBiasPi_boolSignVec {d : ℕ} (δ : ℝ) (u σ : Fin d → Bool) :
    signBiasPi d δ u {boolSignVec σ} =
      ∏ j : Fin d, ENNReal.ofReal ((1 + δ * boolSign (u j) * boolSign (σ j)) / 2) := by
  rw [signBiasPi_def, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp [boolSignVec]
  cases σ j
  · simp only [boolSign_false, mul_neg, mul_one, ← sub_eq_add_neg,
      signBiasMeasure_singleton_neg_one]
  · simp only [boolSign_true, mul_one, signBiasMeasure_singleton_one]

private lemma signBiasPi_boolSignVec_pos {d : ℕ} {δ : ℝ} (hδ : |δ| < 1) (u σ : Fin d → Bool) :
    0 < signBiasPi d δ u {boolSignVec σ} := by
  rw [signBiasPi_boolSignVec, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _; rw [← pos_iff_ne_zero, ENNReal.ofReal_pos]
  cases σ j
  · simpa [boolSign_false] using div_pos (one_sub_mul_boolSign_pos hδ (u j)) zero_lt_two
  · simpa [boolSign_true] using div_pos (one_add_mul_boolSign_pos hδ (u j)) zero_lt_two

/-- Decomposition of `signBiasPi d δ u` as a finite sum of weighted Dirac measures. -/
theorem signBiasPi_eq_sum_dirac {d : ℕ} (δ : ℝ) (u : Fin d → Bool) :
    signBiasPi d δ u =
      ∑ σ : Fin d → Bool, signBiasPi d δ u {boolSignVec σ} • Measure.dirac (boolSignVec σ) := by
  classical
  ext s hs
  let S : Finset (Fin d → ℝ) := Finset.univ.image (boolSignVec (d := d))
  have hae : ∀ᵐ x ∂(signBiasPi d δ u), x ∈ (S : Set (Fin d → ℝ)) :=
    (signBiasPi_ae_mem_pair d δ u).mono fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun j ↦ decide (x j = 1), Finset.mem_univ _, ?_⟩
      ext j
      rcases hx j with hxj | hxj
      · simp [boolSignVec, hxj]
      · norm_num [boolSignVec, hxj]
  have hsplit : signBiasPi d δ u s = signBiasPi d δ u (s ∩ (S : Set (Fin d → ℝ))) := by
    have hu := measure_inter_add_sdiff s S.measurableSet (μ := signBiasPi d δ u)
    have hdiff : signBiasPi d δ u (s \ (S : Set (Fin d → ℝ))) = 0 :=
      measure_mono_null (fun x (hx : x ∈ s \ (S : Set (Fin d → ℝ))) ↦ hx.2) (ae_iff.1 hae)
    rw [hdiff, add_zero] at hu; exact hu.symm
  have hS_eq : s ∩ (S : Set (Fin d → ℝ)) =
      ⋃ σ ∈ (Finset.univ : Finset (Fin d → Bool)),
        (if boolSignVec σ ∈ s then {boolSignVec σ} else ∅) := by
    ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_iUnion, exists_prop, S]
    constructor
    · rintro ⟨hxs, σ, rfl⟩; exact ⟨σ, by simp [hxs]⟩
    · rintro ⟨σ, hmem⟩; by_cases hxs : boolSignVec σ ∈ s
      · simp only [hxs, ↓reduceIte, Set.mem_singleton_iff] at hmem; subst hmem; exact ⟨hxs, σ, rfl⟩
      · simp [hxs] at hmem
  rw [hsplit, hS_eq, measure_biUnion_finset]
  · rw [sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hxs : boolSignVec σ ∈ s <;> simp [hxs]
  · intro σ _ τ _ hne
    change Disjoint (if boolSignVec σ ∈ s then {boolSignVec σ} else ∅)
      (if boolSignVec τ ∈ s then {boolSignVec τ} else ∅)
    by_cases hσ : boolSignVec σ ∈ s
    · by_cases hτ : boolSignVec τ ∈ s
      · simp only [hσ, hτ, ↓reduceIte, Set.disjoint_singleton]
        exact fun heq ↦ hne (boolSignVec_injective heq)
      · simp [hσ, hτ]
    · simp [hσ]
  · intro σ _; by_cases hσ : boolSignVec σ ∈ s <;> simp [hσ]

/-- Pushing `signBiasPi d δ u` through a Markov kernel `κ` decomposes as a finite mixture. -/
theorem comp_signBiasPi_eq_sum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) (δ : ℝ) (u : Fin d → Bool) :
    κ ∘ₘ signBiasPi d δ u =
      ∑ σ : Fin d → Bool, signBiasPi d δ u {boolSignVec σ} • κ (boolSignVec σ) := by
  ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, sum_apply]
  conv_lhs => rw [signBiasPi_eq_sum_dirac δ u, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe κ hs), smul_apply,
    smul_eq_mul]

private lemma kernel_boolSignVec_le_smul {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) {δ : ℝ} (hδ : |δ| < 1) (u σ : Fin d → Bool) :
    κ (boolSignVec σ) ≤
      ENNReal.ofReal ((signBiasPi d δ u).real {boolSignVec σ})⁻¹ • (κ ∘ₘ signBiasPi d δ u) := by
  intro s; rw [smul_apply, smul_eq_mul, comp_signBiasPi_eq_sum κ δ u, sum_apply]
  have hsingle : signBiasPi d δ u {boolSignVec σ} * κ (boolSignVec σ) s ≤
      ∑ τ : Fin d → Bool, (signBiasPi d δ u {boolSignVec τ} • κ (boolSignVec τ)) s :=
    (Finset.single_le_sum (f := fun τ ↦ (signBiasPi d δ u {boolSignVec τ} • κ (boolSignVec τ)) s)
      (fun _ _ ↦ zero_le) (Finset.mem_univ σ)).trans_eq' (by simp [smul_apply, smul_eq_mul])
  have hne0 : (signBiasPi d δ u).real {boolSignVec σ} ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨(signBiasPi_boolSignVec_pos hδ u σ).ne', measure_ne_top _ _⟩
  have hinv : ENNReal.ofReal ((signBiasPi d δ u).real {boolSignVec σ})⁻¹ *
      signBiasPi d δ u {boolSignVec σ} = 1 := by
    have h1 : signBiasPi d δ u {boolSignVec σ} =
        ENNReal.ofReal ((signBiasPi d δ u).real {boolSignVec σ}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [h1, ← ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg), inv_mul_cancel₀ hne0,
      ENNReal.ofReal_one]
  calc κ (boolSignVec σ) s
      = (ENNReal.ofReal ((signBiasPi d δ u).real {boolSignVec σ})⁻¹ *
          signBiasPi d δ u {boolSignVec σ}) * κ (boolSignVec σ) s := by rw [hinv, one_mul]
    _ ≤ ENNReal.ofReal ((signBiasPi d δ u).real {boolSignVec σ})⁻¹ *
          ∑ τ : Fin d → Bool, (signBiasPi d δ u {boolSignVec τ} • κ (boolSignVec τ)) s := by
        rw [mul_assoc]; exact mul_le_mul_right hsingle _

private lemma kernel_boolSignVec_ac {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) {δ : ℝ} (hδ : |δ| < 1) (u σ : Fin d → Bool) :
    κ (boolSignVec σ) ≪ κ ∘ₘ signBiasPi d δ u :=
  absolutelyContinuous_of_le_smul (kernel_boolSignVec_le_smul κ hδ u σ)

private lemma klDiv_kernel_boolSignVec_ne_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1)
    (u σ : Fin d → Bool) :
    klDiv (κ (boolSignVec σ)) (κ ∘ₘ signBiasPi d δ u) ≠ ∞ := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ.le u
  have hpos := signBiasPi_boolSignVec_pos hδ u σ
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_le_of_le_smul (inv_pos.2 (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)))
      (kernel_boolSignVec_le_smul κ hδ u σ))

/-- Exact finite-hypercube mixture identity for the mutual information of
`(signBiasPi d δ u) ⊗ₘ κ`. -/
theorem mutualInfo_compProd_signBiasPi {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) =
      ∑ σ : Fin d → Bool,
        signBiasPi d δ u {boolSignVec σ} * klDiv (κ (boolSignVec σ)) (κ ∘ₘ signBiasPi d δ u) := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ.le u
  set ν := signBiasPi d δ u; set Q := κ ∘ₘ ν
  have hac_σ : ∀ σ : Fin d → Bool, κ (boolSignVec σ) ≪ Q := kernel_boolSignVec_ac κ hδ u
  let ρ : (Fin d → ℝ) × Ω → ℝ≥0∞ := fun p ↦
    ∑ σ : Fin d → Bool, if p.1 = boolSignVec σ then (κ (boolSignVec σ)).rnDeriv Q p.2 else 0
  have hρ_meas : Measurable ρ := Finset.measurable_sum _ fun σ _ ↦ Measurable.ite
    ((measurableSet_singleton (boolSignVec σ)).preimage measurable_fst)
    ((Measure.measurable_rnDeriv (κ (boolSignVec σ)) Q).comp measurable_snd) measurable_const
  have hcomp_eq : ν ⊗ₘ κ = (ν.prod Q).withDensity ρ := by
    ext A hA
    rw [Measure.compProd_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_prod _ (hρ_meas.indicator hA).aemeasurable]
    conv_lhs => dsimp only [ν]; rw [signBiasPi_eq_sum_dirac δ u, lintegral_finsetSum_measure]
    conv_rhs => dsimp only [ν]; rw [signBiasPi_eq_sum_dirac δ u, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hdir1 : ∫⁻ a, (κ a) (Prod.mk a ⁻¹' A) ∂Measure.dirac (boolSignVec σ) =
        (κ (boolSignVec σ)) (Prod.mk (boolSignVec σ) ⁻¹' A) :=
      lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hA)
    have hdir2 : ∫⁻ a, ∫⁻ y, A.indicator ρ (a, y) ∂Q ∂Measure.dirac (boolSignVec σ) =
        ∫⁻ y, A.indicator ρ (boolSignVec σ, y) ∂Q :=
      lintegral_dirac' _ (hρ_meas.indicator hA).lintegral_prod_right'
    rw [lintegral_smul_measure, lintegral_smul_measure, hdir1, hdir2, smul_eq_mul, smul_eq_mul]
    congr 1
    have hslice : (fun y ↦ A.indicator ρ (boolSignVec σ, y)) =
        (Prod.mk (boolSignVec σ) ⁻¹' A).indicator ((κ (boolSignVec σ)).rnDeriv Q) := by
      ext y; by_cases hy : (boolSignVec σ, y) ∈ A
      · have hy' : y ∈ Prod.mk (boolSignVec σ) ⁻¹' A := hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']; dsimp [ρ]
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hne
          exact ite_eq_right_iff.2 fun heq ↦ absurd (boolSignVec_injective heq).symm hne
        · exact fun hmem ↦ absurd (Finset.mem_univ σ) hmem
      · have hy' : y ∉ Prod.mk (boolSignVec σ) ⁻¹' A := hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [hslice, lintegral_indicator (measurable_prodMk_left hA),
      Measure.setLIntegral_rnDeriv (hac_σ σ)]
  have hac_joint : ν ⊗ₘ κ ≪ ν.prod Q := by
    rw [hcomp_eq]; exact withDensity_absolutelyContinuous _ _
  have hrn_joint : (ν ⊗ₘ κ).rnDeriv (ν.prod Q) =ᵐ[ν.prod Q] ρ := by
    rw [hcomp_eq]; exact Measure.rnDeriv_withDensity (ν.prod Q) hρ_meas
  rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
    klDiv_eq_lintegral_klFun_of_ac hac_joint]
  calc ∫⁻ p, ENNReal.ofReal (klFun (((ν ⊗ₘ κ).rnDeriv (ν.prod Q) p).toReal)) ∂(ν.prod Q)
      = ∫⁻ p, ENNReal.ofReal (klFun (ρ p).toReal) ∂(ν.prod Q) :=
        lintegral_congr_ae (by filter_upwards [hrn_joint] with p hp; rw [hp])
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun (ρ (x, y)).toReal) ∂Q ∂ν :=
        lintegral_prod _ (Measurable.ennreal_ofReal (measurable_klFun.comp
          (Measurable.ennreal_toReal hρ_meas))).aemeasurable
    _ = ∑ σ : Fin d → Bool,
          ν {boolSignVec σ} * ∫⁻ y, ENNReal.ofReal (klFun (ρ (boolSignVec σ, y)).toReal) ∂Q := by
        conv_lhs => dsimp only [ν]; rw [signBiasPi_eq_sum_dirac δ u, lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hdir : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun (ρ (x, y)).toReal) ∂Q
              ∂Measure.dirac (boolSignVec σ) =
            ∫⁻ y, ENNReal.ofReal (klFun (ρ (boolSignVec σ, y)).toReal) ∂Q :=
          lintegral_dirac' _ (Measurable.ennreal_ofReal
            (measurable_klFun.comp (Measurable.ennreal_toReal hρ_meas))).lintegral_prod_right'
        rw [lintegral_smul_measure, hdir, smul_eq_mul]
    _ = ∑ σ : Fin d → Bool, ν {boolSignVec σ} * klDiv (κ (boolSignVec σ)) Q := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
        rw [klDiv_eq_lintegral_klFun_of_ac (hac_σ σ)]
        refine lintegral_congr fun y ↦ ?_; dsimp [ρ]; rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hne
          exact ite_eq_right_iff.2 fun heq ↦ absurd (boolSignVec_injective heq).symm hne
        · exact fun hmem ↦ absurd (Finset.mem_univ σ) hmem

/-- For `|δ| < 1` and any Markov kernel `κ`, `mutualInfo ((signBiasPi d δ u) ⊗ₘ κ)` is finite. -/
theorem mutualInfo_compProd_signBiasPi_ne_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) ≠ ∞ := by
  rw [mutualInfo_compProd_signBiasPi κ hδ u, ENNReal.sum_ne_top]
  exact fun σ _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (klDiv_kernel_boolSignVec_ne_top κ hδ u σ)

private lemma comp_signBiasPi_flip_le_smul {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) (j : Fin d) :
    κ ∘ₘ signBiasPi d δ (hypercubeFlip u j) ≤
      ENNReal.ofReal ((1 + |δ|) / (1 - |δ|)) • (κ ∘ₘ signBiasPi d δ u) := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.bind_apply hs κ.aemeasurable,
    Measure.bind_apply hs κ.aemeasurable, ← lintegral_const_mul _ (Kernel.measurable_coe κ hs),
    signBiasPi_flip_eq_withDensity hδ u j, lintegral_withDensity_eq_lintegral_mul₀
      (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      (Kernel.measurable_coe κ hs).aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [signBiasPi_ae_mem_pair d δ u] with x hx
  have h1m : 0 < 1 - |δ| := by linarith
  have hr_le : (1 - δ * boolSign (u j) * x j) / (1 + δ * boolSign (u j) * x j) ≤
      (1 + |δ|) / (1 - |δ|) := by
    have hden : 1 - |δ| ≤ 1 + δ * boolSign (u j) * x j := by
      rcases hx j with h | h <;> cases u j <;>
        simp only [h, boolSign_true, boolSign_false, mul_one, mul_neg] <;>
        linarith [le_abs_self δ, neg_le_abs δ]
    have hnum : 1 - δ * boolSign (u j) * x j ≤ 1 + |δ| := by
      rcases hx j with h | h <;> cases u j <;>
        simp only [h, boolSign_true, boolSign_false, mul_one, mul_neg] <;>
        linarith [le_abs_self δ, neg_le_abs δ]
    exact div_le_div₀ (by linarith [abs_nonneg δ]) hnum h1m hden
  dsimp only [Pi.mul_apply]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hr_le) zero_le

private lemma chiSqDiv_comp_signBiasPi_flip_ne_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool)
    (j : Fin d) :
    chiSqDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u) ≠ ∞ := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ.le u
  set Q := κ ∘ₘ signBiasPi d δ u; set Qj := κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)
  let M : ℝ := (1 + |δ|) / (1 - |δ|)
  have hM_pos : 0 < M := div_pos (by linarith [abs_nonneg δ]) (by linarith)
  have hsmul := comp_signBiasPi_flip_le_smul κ hδ u j
  rw [chiSqDiv_of_ac (absolutelyContinuous_of_le_smul hsmul)]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max M 1 ^ 2)) ENNReal.ofReal_ne_top ?_
  calc ∫⁻ y, ENNReal.ofReal (((Qj.rnDeriv Q y).toReal - 1) ^ 2) ∂Q
      ≤ ∫⁻ _y, ENNReal.ofReal (max M 1 ^ 2) ∂Q := lintegral_mono_ae (by
          filter_upwards [rnDeriv_ae_le_of_le_smul hsmul, Qj.rnDeriv_lt_top Q] with y hry htop
          refine ENNReal.ofReal_le_ofReal ?_
          have hry' : (Qj.rnDeriv Q y).toReal ≤ M :=
            ((ENNReal.toReal_le_toReal htop.ne ENNReal.ofReal_ne_top).2 hry).trans_eq
              (ENNReal.toReal_ofReal hM_pos.le)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2
            ⟨by linarith [ENNReal.toReal_nonneg (a := Qj.rnDeriv Q y), le_max_right M 1],
             by linarith [le_max_left M 1]⟩) 2)
    _ = ENNReal.ofReal (max M 1 ^ 2) := by simp

private lemma signBiasPi_flip_boolSignVec {d : ℕ} {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool)
    (j : Fin d) (σ : Fin d → Bool) :
    signBiasPi d δ (hypercubeFlip u j) {boolSignVec σ} =
      ENNReal.ofReal ((1 - δ * boolSign (u j) * boolSign (σ j)) /
        (1 + δ * boolSign (u j) * boolSign (σ j))) *
          signBiasPi d δ u {boolSignVec σ} := by
  rw [signBiasPi_boolSignVec, signBiasPi_boolSignVec, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∏ k ∈ Finset.univ.erase j,
        ENNReal.ofReal ((1 + δ * boolSign (hypercubeFlip u j k) * boolSign (σ k)) / 2) =
      ∏ k ∈ Finset.univ.erase j,
        ENNReal.ofReal ((1 + δ * boolSign (u k) * boolSign (σ k)) / 2) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hypercubeFlip_of_ne u (Finset.ne_of_mem_erase hk)]
  rw [hrest, ← mul_assoc, hypercubeFlip_self]; congr 1
  have hr_nn : 0 ≤ (1 - δ * boolSign (u j) * boolSign (σ j)) /
      (1 + δ * boolSign (u j) * boolSign (σ j)) := by
    cases σ j
    · simpa [boolSign_false, sub_eq_add_neg] using
        div_nonneg (one_add_mul_boolSign_pos hδ (u j)).le (one_sub_mul_boolSign_pos hδ (u j)).le
    · simpa [boolSign_true] using
        div_nonneg (one_sub_mul_boolSign_pos hδ (u j)).le (one_add_mul_boolSign_pos hδ (u j)).le
  have h1p : 0 < 1 + δ := by linarith [(abs_lt.1 hδ).1]
  have h1m : 0 < 1 - δ := by linarith [(abs_lt.1 hδ).2]
  rw [← ENNReal.ofReal_mul hr_nn]; congr 1
  cases u j <;> cases σ j <;>
    simp only [Bool.not_false, Bool.not_true, boolSign_true, boolSign_false, mul_one, mul_neg,
      sub_neg_eq_add, ← sub_eq_add_neg] <;> field_simp [h1p.ne', h1m.ne']

private lemma comp_signBiasPi_rnDeriv_sum_ae {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∀ᵐ y ∂(κ ∘ₘ signBiasPi d δ u),
      ∑ σ : Fin d → Bool, (signBiasPi d δ u).real {boolSignVec σ} *
        ((κ (boolSignVec σ)).rnDeriv (κ ∘ₘ signBiasPi d δ u) y).toReal = 1 := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ.le u
  set ν := signBiasPi d δ u; set Q := κ ∘ₘ ν
  let f : Ω → ℝ≥0∞ :=
    fun y ↦ ∑ σ : Fin d → Bool, ν {boolSignVec σ} * (κ (boolSignVec σ)).rnDeriv Q y
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun σ _ ↦ (Measure.measurable_rnDeriv _ _).const_mul _
  have hwith : Q = Q.withDensity f := by
    ext s hs; rw [withDensity_apply _ hs]
    have hsum_lint : ∫⁻ y in s, f y ∂Q =
        ∑ σ : Fin d → Bool, ν {boolSignVec σ} * ∫⁻ y in s, (κ (boolSignVec σ)).rnDeriv Q y ∂Q := by
      simp only [f]
      rw [lintegral_finsetSum _ fun σ _ ↦
        (Measure.measurable_rnDeriv (κ (boolSignVec σ)) Q).const_mul _]
      exact Finset.sum_congr rfl fun σ _ ↦
        lintegral_const_mul _ (Measure.measurable_rnDeriv (κ (boolSignVec σ)) Q)
    rw [hsum_lint]; change (κ ∘ₘ signBiasPi d δ u) s = _
    rw [comp_signBiasPi_eq_sum κ δ u, sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.setLIntegral_rnDeriv (kernel_boolSignVec_ac κ hδ u σ)]
  have hdens : f =ᵐ[Q] 1 := by
    have hrn := Measure.rnDeriv_withDensity Q hf_meas
    rw [← hwith] at hrn; exact hrn.symm.trans (Measure.rnDeriv_self Q)
  filter_upwards [hdens, ae_all_iff.2 fun σ ↦ (κ (boolSignVec σ)).rnDeriv_lt_top Q] with y hy htop
  have hy' : (f y).toReal = 1 := by rw [hy]; simp
  dsimp [f] at hy'
  rw [ENNReal.toReal_sum (fun σ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (htop σ).ne)] at hy'
  simpa only [ENNReal.toReal_mul, Measure.real] using hy'

private lemma comp_signBiasPi_flip_toReal_rnDeriv_sub_one_ae {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1)
    (u : Fin d → Bool) (j : Fin d) :
    (fun y ↦ (((κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)).rnDeriv
        (κ ∘ₘ signBiasPi d δ u) y).toReal - 1)) =ᵐ[κ ∘ₘ signBiasPi d δ u]
      fun y ↦ (-2 * δ * boolSign (u j) / (1 - δ ^ 2)) *
        ∑ σ : Fin d → Bool, (boolSign (σ j) - δ * boolSign (u j)) *
          ((signBiasPi d δ u).real {boolSignVec σ} *
            ((κ (boolSignVec σ)).rnDeriv (κ ∘ₘ signBiasPi d δ u) y).toReal) := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ.le u
  set ν := signBiasPi d δ u; set Q := κ ∘ₘ ν
  let r_fn : (Fin d → Bool) → ℝ := fun σ ↦
    (1 - δ * boolSign (u j) * boolSign (σ j)) / (1 + δ * boolSign (u j) * boolSign (σ j))
  have hr_nonneg : ∀ σ, 0 ≤ r_fn σ := fun σ ↦ by
    dsimp [r_fn]; cases σ j
    · simpa [boolSign_false, sub_eq_add_neg] using
        div_nonneg (one_add_mul_boolSign_pos hδ (u j)).le (one_sub_mul_boolSign_pos hδ (u j)).le
    · simpa [boolSign_true] using
        div_nonneg (one_sub_mul_boolSign_pos hδ (u j)).le (one_add_mul_boolSign_pos hδ (u j)).le
  let g : Ω → ℝ≥0∞ := fun y ↦ ∑ σ : Fin d → Bool,
    ENNReal.ofReal (r_fn σ) * ν {boolSignVec σ} * (κ (boolSignVec σ)).rnDeriv Q y
  have hg_meas : Measurable g := Finset.measurable_sum _ fun σ _ ↦
    (Measure.measurable_rnDeriv (κ (boolSignVec σ)) Q).const_mul _
  have hQflip_dens : κ ∘ₘ signBiasPi d δ (hypercubeFlip u j) = Q.withDensity g := by
    ext s hs; rw [withDensity_apply _ hs]
    have hsum_lint : ∫⁻ y in s, g y ∂Q =
        ∑ σ : Fin d → Bool, ENNReal.ofReal (r_fn σ) * ν {boolSignVec σ} *
          ∫⁻ y in s, (κ (boolSignVec σ)).rnDeriv Q y ∂Q := by
      simp only [g]
      rw [lintegral_finsetSum _ fun σ _ ↦
        (Measure.measurable_rnDeriv (κ (boolSignVec σ)) Q).const_mul _]
      exact Finset.sum_congr rfl fun σ _ ↦
        lintegral_const_mul _ (Measure.measurable_rnDeriv (κ (boolSignVec σ)) Q)
    rw [hsum_lint, comp_signBiasPi_eq_sum κ δ (hypercubeFlip u j), sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_apply, smul_eq_mul, signBiasPi_flip_boolSignVec hδ u j σ,
      Measure.setLIntegral_rnDeriv (kernel_boolSignVec_ac κ hδ u σ)]
  have hrn_j := Measure.rnDeriv_withDensity Q hg_meas
  rw [← hQflip_dens] at hrn_j
  filter_upwards [hrn_j, ae_all_iff.2 fun σ ↦ (κ (boolSignVec σ)).rnDeriv_lt_top Q,
    comp_signBiasPi_rnDeriv_sum_ae κ hδ u] with y hy htop hsum1
  rw [hy]; dsimp [g]
  rw [ENNReal.toReal_sum (fun σ _ ↦ ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (htop σ).ne)]
  have hterm : ∑ σ : Fin d → Bool,
        (ENNReal.ofReal (r_fn σ) * ν {boolSignVec σ} *
          (κ (boolSignVec σ)).rnDeriv Q y).toReal - 1 =
      ∑ σ : Fin d → Bool, (r_fn σ - 1) *
        (ν.real {boolSignVec σ} * ((κ (boolSignVec σ)).rnDeriv Q y).toReal) := by
    conv_lhs => rw [hsum1.symm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hr_nonneg σ)]
    dsimp only [Measure.real]; ring
  rw [hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hp : 0 < 1 + δ := by linarith [(abs_lt.1 hδ).1]
  have hm : 0 < 1 - δ := by linarith [(abs_lt.1 hδ).2]
  have h1d2 : 1 - δ ^ 2 ≠ 0 := by nlinarith [sq_abs δ, abs_nonneg δ]
  have hr_id : r_fn σ - 1 =
      (-2 * δ * boolSign (u j) / (1 - δ ^ 2)) * (boolSign (σ j) - δ * boolSign (u j)) := by
    dsimp [r_fn]
    cases σ j <;> cases u j <;>
      simp only [boolSign_true, boolSign_false, mul_one, mul_neg, sub_neg_eq_add,
        ← sub_eq_add_neg, neg_mul, neg_neg] <;> field_simp [hp.ne', hm.ne', h1d2] <;> ring
  rw [hr_id, mul_assoc]

private lemma sum_sq_rnDeriv_sub_one_le_pointwise {d : ℕ} {δ : ℝ} (hδ : |δ| < 1)
    (u : Fin d → Bool) {q : (Fin d → Bool) → ℝ} (hq_nn : ∀ σ, 0 ≤ q σ)
    (hq_sum : ∑ σ : Fin d → Bool, (signBiasPi d δ u).real {boolSignVec σ} * q σ = 1) :
    ∑ j : Fin d, ((-2 * δ * boolSign (u j) / (1 - δ ^ 2)) *
        ∑ σ : Fin d → Bool, (boolSign (σ j) - δ * boolSign (u j)) *
          ((signBiasPi d δ u).real {boolSignVec σ} * q σ)) ^ 2 ≤
      (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        ∑ σ : Fin d → Bool, (signBiasPi d δ u).real {boolSignVec σ} * klFun (q σ) := by
  set ν := signBiasPi d δ u
  let post : Measure (Fin d → ℝ) :=
    ∑ σ : Fin d → Bool, ENNReal.ofReal (ν.real {boolSignVec σ} * q σ) •
      Measure.dirac (boolSignVec σ)
  have hprob_post : IsProbabilityMeasure post := by
    refine ⟨?_⟩; dsimp [post]; rw [sum_apply]
    have hdir_sum : (∑ σ : Fin d → Bool, (ENNReal.ofReal (ν.real {boolSignVec σ} * q σ) •
        Measure.dirac (boolSignVec σ)) Set.univ) =
        ∑ σ : Fin d → Bool, ENNReal.ofReal (ν.real {boolSignVec σ} * q σ) :=
      Finset.sum_congr rfl fun σ _ ↦ by simp
    have hofsum : ∑ σ : Fin d → Bool, ENNReal.ofReal (ν.real {boolSignVec σ} * q σ) =
        ENNReal.ofReal (∑ σ : Fin d → Bool, ν.real {boolSignVec σ} * q σ) :=
      (ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (hq_nn σ))).symm
    rw [hdir_sum, hofsum, hq_sum, ENNReal.ofReal_one]
  have hint_post : ∀ j : Fin d,
      ∫ x, (x j - δ * boolSign (u j)) ∂post =
        ∑ σ : Fin d → Bool, (boolSign (σ j) - δ * boolSign (u j)) *
          (ν.real {boolSignVec σ} * q σ) := fun j ↦ by
    dsimp [post]
    rw [integral_finsetSum_measure fun σ _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hreal : ν.real {boolSignVec σ} * q σ = (ν {boolSignVec σ}).toReal * q σ := rfl
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, hreal,
      ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hq_nn σ))]
    simp only [boolSignVec]; ring
  let g_y : (Fin d → ℝ) → ℝ≥0∞ :=
    fun x ↦ ∑ σ : Fin d → Bool, if x = boolSignVec σ then ENNReal.ofReal (q σ) else 0
  have hg_y_meas : Measurable g_y := Finset.measurable_sum _ fun σ _ ↦
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hg_val : ∀ σ : Fin d → Bool, g_y (boolSignVec σ) = ENNReal.ofReal (q σ) := fun σ ↦ by
    dsimp [g_y]; rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; exact ite_eq_right_iff.2 fun heq ↦ absurd (boolSignVec_injective heq).symm hne
    · exact fun hm ↦ absurd (Finset.mem_univ σ) hm
  have hpost_dens : post = ν.withDensity g_y := by
    ext A hA; rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    conv_rhs => dsimp only [ν]; rw [signBiasPi_eq_sum_dirac δ u, lintegral_finsetSum_measure]
    dsimp [post]; rw [sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hdir : ∫⁻ a, A.indicator g_y a ∂Measure.dirac (boolSignVec σ) =
        A.indicator g_y (boolSignVec σ) := lintegral_dirac' _ (hg_y_meas.indicator hA)
    rw [lintegral_smul_measure, hdir, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA]
    by_cases hmem : boolSignVec σ ∈ A
    · have hreal : ν.real {boolSignVec σ} * q σ = (ν {boolSignVec σ}).toReal * q σ := rfl
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, hg_val σ,
        hreal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
    · simp [Set.indicator_of_notMem hmem]
  have hpost_ac : post ≪ ν := by rw [hpost_dens]; exact withDensity_absolutelyContinuous _ _
  have hpost_rn := Measure.rnDeriv_withDensity ν hg_y_meas
  rw [← hpost_dens] at hpost_rn
  have hkl_post_eq : klDiv post ν =
      ∑ σ : Fin d → Bool, ENNReal.ofReal (klFun (q σ)) * ν {boolSignVec σ} := by
    rw [klDiv_eq_lintegral_klFun_of_ac hpost_ac]
    calc ∫⁻ x, ENNReal.ofReal (klFun ((post.rnDeriv ν x).toReal)) ∂ν
        = ∫⁻ x, ENNReal.ofReal (klFun (g_y x).toReal) ∂ν :=
          lintegral_congr_ae (by filter_upwards [hpost_rn] with x hx; rw [hx])
      _ = ∑ σ : Fin d → Bool, ENNReal.ofReal (klFun (q σ)) * ν {boolSignVec σ} := by
          conv_lhs => dsimp only [ν]; rw [signBiasPi_eq_sum_dirac δ u, lintegral_finsetSum_measure]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hdir : ∫⁻ x, ENNReal.ofReal (klFun (g_y x).toReal) ∂Measure.dirac (boolSignVec σ) =
              ENNReal.ofReal (klFun (g_y (boolSignVec σ)).toReal) :=
            lintegral_dirac' _ (Measurable.ennreal_ofReal
              (measurable_klFun.comp (Measurable.ennreal_toReal hg_y_meas)))
          rw [lintegral_smul_measure, hdir, smul_eq_mul, hg_val σ,
            ENNReal.toReal_ofReal (hq_nn σ), mul_comm]
  have hkl_post_ne_top : klDiv post ν ≠ ∞ := by
    rw [hkl_post_eq, ENNReal.sum_ne_top]
    exact fun σ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hkl_post_real : (klDiv post ν).toReal =
      ∑ σ : Fin d → Bool, ν.real {boolSignVec σ} * klFun (q σ) := by
    rw [hkl_post_eq, ENNReal.toReal_sum (fun σ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (klFun_nonneg (hq_nn σ)), mul_comm]; rfl
  have hproj := sum_sq_integral_sub_le_two_mul_toReal_klDiv hδ.le u hkl_post_ne_top
  rw [hkl_post_real] at hproj
  have hc_sq : ∀ j : Fin d, (-2 * δ * boolSign (u j) / (1 - δ ^ 2)) ^ 2 =
      4 * δ ^ 2 / (1 - δ ^ 2) ^ 2 := fun j ↦ by
    rw [div_pow, show (-2 * δ * boolSign (u j)) ^ 2 = 4 * δ ^ 2 by
      linear_combination 4 * δ ^ 2 * boolSign_sq (u j)]
  calc ∑ j : Fin d, ((-2 * δ * boolSign (u j) / (1 - δ ^ 2)) *
          ∑ σ : Fin d → Bool, (boolSign (σ j) - δ * boolSign (u j)) *
            (ν.real {boolSignVec σ} * q σ)) ^ 2
      = (4 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
          ∑ j : Fin d, (∫ x, (x j - δ * boolSign (u j)) ∂post) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hint_post j, mul_pow, hc_sq j]
    _ ≤ (4 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
          (2 * ∑ σ : Fin d → Bool, ν.real {boolSignVec σ} * klFun (q σ)) :=
        mul_le_mul_of_nonneg_left hproj (by positivity)
    _ = (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
          ∑ σ : Fin d → Bool, ν.real {boolSignVec σ} * klFun (q σ) := by ring

/-- **Strong data-processing inequality (`χ²`-form) for `signBiasPi`**. -/
theorem sum_chiSqDiv_comp_signBiasPi_flip_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d, chiSqDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u) ≤
      ENNReal.ofReal (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ.le u
  set ν := signBiasPi d δ u; set Q := κ ∘ₘ ν
  let Qflip : Fin d → Measure Ω := fun j ↦ κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)
  let q : (Fin d → Bool) → Ω → ℝ := fun σ y ↦ ((κ (boolSignVec σ)).rnDeriv Q y).toReal
  have hchi_ne_top := chiSqDiv_comp_signBiasPi_flip_ne_top κ hδ u
  have hpointwise : ∀ᵐ y ∂Q,
      ∑ j : Fin d, (((Qflip j).rnDeriv Q y).toReal - 1) ^ 2 ≤
        (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
          ∑ σ : Fin d → Bool, ν.real {boolSignVec σ} * klFun (q σ y) := by
    have hL_all := ae_all_iff.2 (comp_signBiasPi_flip_toReal_rnDeriv_sub_one_ae κ hδ u)
    filter_upwards [hL_all, comp_signBiasPi_rnDeriv_sum_ae κ hδ u] with y hyL hysum
    calc ∑ j : Fin d, (((Qflip j).rnDeriv Q y).toReal - 1) ^ 2
        = ∑ j : Fin d, ((-2 * δ * boolSign (u j) / (1 - δ ^ 2)) *
            ∑ σ : Fin d → Bool, (boolSign (σ j) - δ * boolSign (u j)) *
              (ν.real {boolSignVec σ} * q σ y)) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hyL j]
      _ ≤ (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
            ∑ σ : Fin d → Bool, ν.real {boolSignVec σ} * klFun (q σ y) :=
          sum_sq_rnDeriv_sub_one_le_pointwise hδ u (fun _ ↦ ENNReal.toReal_nonneg) hysum
  have hint_lhs : ∀ j : Fin d,
      Integrable (fun y ↦ (((Qflip j).rnDeriv Q y).toReal - 1) ^ 2) Q := fun j ↦
    integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top (hchi_ne_top j)
  have hint_kl : ∀ σ : Fin d → Bool, Integrable (fun y ↦ klFun (q σ y)) Q := fun σ ↦
    (integrable_klFun_rnDeriv_iff (kernel_boolSignVec_ac κ hδ u σ)).2
      (klDiv_ne_top_iff.1 (klDiv_kernel_boolSignVec_ne_top κ hδ u σ)).2
  have hint_mono := integral_mono_ae (integrable_finsetSum _ fun j _ ↦ hint_lhs j)
    ((integrable_finsetSum _ fun σ _ ↦ (hint_kl σ).const_mul _).const_mul _) hpointwise
  rw [integral_finsetSum _ fun j _ ↦ hint_lhs j, integral_const_mul,
    integral_finsetSum _ fun σ _ ↦ (hint_kl σ).const_mul _] at hint_mono
  have hreal_bound : ∑ j : Fin d, (chiSqDiv (Qflip j) Q).toReal ≤
      (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * (mutualInfo (ν ⊗ₘ κ)).toReal := by
    have hlhs_eq : ∑ j : Fin d, ∫ y, (((Qflip j).rnDeriv Q y).toReal - 1) ^ 2 ∂Q =
        ∑ j : Fin d, (chiSqDiv (Qflip j) Q).toReal :=
      Finset.sum_congr rfl fun j _ ↦ integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv (hchi_ne_top j)
    have hrhs_eq : (∑ σ : Fin d → Bool, ∫ y, ν.real {boolSignVec σ} * klFun (q σ y) ∂Q) =
        (mutualInfo (ν ⊗ₘ κ)).toReal := by
      rw [mutualInfo_compProd_signBiasPi κ hδ u, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [integral_const_mul, ← toReal_klDiv_eq_integral_klFun (kernel_boolSignVec_ac κ hδ u σ),
          ENNReal.toReal_mul]; rfl
      · exact fun σ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
          (klDiv_kernel_boolSignVec_ne_top κ hδ u σ)
    rwa [hlhs_eq, hrhs_eq] at hint_mono
  have hsum_ofReal : ∑ j : Fin d, chiSqDiv (Qflip j) Q =
      ENNReal.ofReal (∑ j : Fin d, (chiSqDiv (Qflip j) Q).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_toReal (hchi_ne_top j)).symm
  rw [hsum_ofReal, ← ENNReal.ofReal_toReal (mutualInfo_compProd_signBiasPi_ne_top κ hδ u),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal_bound

private lemma sum_toReal_le_of_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∑ j ∈ s, f j ≤ ENNReal.ofReal c * m) :
    ∑ j ∈ s, (f j).toReal ≤ c * m.toReal := by
  have htop_rhs : ENNReal.ofReal c * m ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
  have hne : ∑ j ∈ s, f j ≠ ∞ := ne_top_of_le_ne_top htop_rhs h
  have h1 := ENNReal.toReal_mono htop_rhs h
  rw [ENNReal.toReal_sum (fun j hj ↦ ne_top_of_le_ne_top hne (Finset.single_le_sum (fun _ _ ↦
    zero_le) hj)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h1
  exact h1

/-- **Real-valued SDPI (`χ²`-form)** for `signBiasPi`. -/
theorem sum_toReal_chiSqDiv_comp_signBiasPi_flip_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d,
        (chiSqDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u)).toReal ≤
      (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * (mutualInfo ((signBiasPi d δ u) ⊗ₘ κ)).toReal :=
  sum_toReal_le_of_sum_le Finset.univ (by positivity)
    (mutualInfo_compProd_signBiasPi_ne_top κ hδ u) (sum_chiSqDiv_comp_signBiasPi_flip_le κ hδ u)

/-- **Strong data-processing inequality (`KL`-form) for `signBiasPi`**. -/
theorem sum_klDiv_comp_signBiasPi_flip_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u) ≤
      ENNReal.ofReal (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) *
        mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) :=
  (Finset.sum_le_sum fun _ _ ↦ klDiv_le_chiSqDiv _ _).trans
    (sum_chiSqDiv_comp_signBiasPi_flip_le κ hδ u)

/-- **Real-valued SDPI (`KL`-form)** for `signBiasPi`. -/
theorem sum_toReal_klDiv_comp_signBiasPi_flip_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d,
        (klDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u)).toReal ≤
      (8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * (mutualInfo ((signBiasPi d δ u) ⊗ₘ κ)).toReal :=
  sum_toReal_le_of_sum_le Finset.univ (by positivity)
    (mutualInfo_compProd_signBiasPi_ne_top κ hδ u) (sum_klDiv_comp_signBiasPi_flip_le κ hδ u)

/-- Finite-alphabet mutual information upper bound `I(X; Y) ≤ log |Ω|` for `signBiasPi`. -/
theorem mutualInfo_compProd_signBiasPi_le_log_card {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| ≤ 1) (u : Fin d → Bool) :
    mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) ≤ ENNReal.ofReal (Real.log (Fintype.card Ω)) := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ u
  let unif : Measure Ω := ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have hunif_prob : IsProbabilityMeasure unif := ⟨by
    dsimp [unif]; rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]⟩
  have hgolden := klDiv_fst_prod_eq_mutualInfo_add ((signBiasPi d δ u) ⊗ₘ κ) unif
  have hmi_le : mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) ≤
      klDiv ((signBiasPi d δ u) ⊗ₘ κ) ((signBiasPi d δ u).prod unif) := by
    calc mutualInfo ((signBiasPi d δ u) ⊗ₘ κ)
        ≤ mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) +
            klDiv ((signBiasPi d δ u) ⊗ₘ κ).snd unif := le_self_add
      _ = klDiv ((signBiasPi d δ u) ⊗ₘ κ) (((signBiasPi d δ u) ⊗ₘ κ).fst.prod unif) := hgolden.symm
      _ = klDiv ((signBiasPi d δ u) ⊗ₘ κ) ((signBiasPi d δ u).prod unif) := by
          rw [Measure.fst_compProd (signBiasPi d δ u) κ]
  have hle_smul : (signBiasPi d δ u) ⊗ₘ κ ≤
      ENNReal.ofReal (Fintype.card Ω : ℝ) • ((signBiasPi d δ u).prod unif) := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.compProd_apply hA, Measure.prod_apply hA,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hA)]
    refine lintegral_mono fun x ↦ ?_
    have h1 : ENNReal.ofReal (Fintype.card Ω : ℝ) * unif (Prod.mk x ⁻¹' A) =
        Measure.count (Prod.mk x ⁻¹' A) := by
      dsimp [unif]; rw [smul_apply, smul_eq_mul, ENNReal.ofReal_natCast, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    rw [h1]
    rcases Set.eq_empty_or_nonempty (Prod.mk x ⁻¹' A) with hemp | ⟨y, hy⟩
    · simp [hemp]
    · calc (κ x) (Prod.mk x ⁻¹' A) ≤ 1 := prob_le_one
        _ = Measure.count ({y} : Set Ω) := by simp
        _ ≤ Measure.count (Prod.mk x ⁻¹' A) := measure_mono (Set.singleton_subset_iff.2 hy)
  exact hmi_le.trans (klDiv_le_of_le_smul hcard_pos hle_smul)

/-- **Communication-constrained SDPI** for finite output alphabet `Ω`. -/
theorem sum_klDiv_comp_signBiasPi_flip_le_log_card {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * Real.log (Fintype.card Ω)) :=
  (sum_klDiv_comp_signBiasPi_flip_le κ hδ u).trans ((mul_le_mul_right
    (mutualInfo_compProd_signBiasPi_le_log_card κ hδ.le u) _).trans_eq
    (ENNReal.ofReal_mul (by positivity)).symm)

/-- **`b`-bit communication-constrained SDPI**: if `|Ω| ≤ 2 ^ b`, then
`∑ j, KL(κ ∘ₘ P_{u^j} ‖ κ ∘ₘ P_u) ≤ (8 * δ² / (1 - δ²)²) * b * log 2`. -/
theorem sum_klDiv_comp_signBiasPi_flip_le_mul_log_two {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] {d b : ℕ}
    (hb : Fintype.card Ω ≤ 2 ^ b) (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ]
    {δ : ℝ} (hδ : |δ| < 1) (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * (b * Real.log 2)) := by
  refine (sum_klDiv_comp_signBiasPi_flip_le_log_card κ hδ u).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hb
  calc Real.log (Fintype.card Ω) ≤ Real.log ((2 : ℝ) ^ b) :=
        Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hle
    _ = b * Real.log 2 := by rw [Real.log_pow]

/-- Under `ε`-local differential privacy (`∀ x x', κ x ≤ exp ε • κ x'`),
`I(X; Y) ≤ min ε ((exp ε - 1)²)`. -/
theorem mutualInfo_compProd_signBiasPi_le_of_ratio_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ ε : ℝ} (hδ : |δ| < 1) (hε : 0 ≤ ε)
    (hldp : ∀ x x' : Fin d → ℝ, κ x ≤ ENNReal.ofReal (Real.exp ε) • κ x')
    (u : Fin d → Bool) :
    mutualInfo ((signBiasPi d δ u) ⊗ₘ κ) ≤
      ENNReal.ofReal (min ε ((Real.exp ε - 1) ^ 2)) := by
  have hprob_ν := isProbabilityMeasure_signBiasPi d hδ.le u
  set ν := signBiasPi d δ u; set Q := κ ∘ₘ ν
  have hκ_le : ∀ x : Fin d → ℝ, κ x ≤ ENNReal.ofReal (Real.exp ε) • Q := fun x ↦
    Measure.le_iff.2 fun s hs ↦ by
      rw [smul_apply, smul_eq_mul, Measure.bind_apply hs κ.aemeasurable,
        ← lintegral_const_mul _ (Kernel.measurable_coe κ hs)]
      calc κ x s = ∫⁻ _x', κ x s ∂ν := by simp
        _ ≤ ∫⁻ x', ENNReal.ofReal (Real.exp ε) * κ x' s ∂ν :=
            lintegral_mono fun x' ↦ by simpa [smul_apply, smul_eq_mul] using hldp x x' s
  have hQ_le : ∀ x : Fin d → ℝ, ENNReal.ofReal (Real.exp (-ε)) • Q ≤ κ x := fun x ↦
    Measure.le_iff.2 fun s hs ↦ by
      have hq : Q s ≤ ENNReal.ofReal (Real.exp ε) * κ x s := by
        change (κ ∘ₘ ν) s ≤ _; rw [Measure.bind_apply hs κ.aemeasurable]
        exact (lintegral_mono fun x' ↦ by
          simpa [smul_apply, smul_eq_mul] using hldp x' x s).trans_eq (by simp)
      have hinv : ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      rw [smul_apply, smul_eq_mul]
      calc ENNReal.ofReal (Real.exp (-ε)) * Q s
          ≤ ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * κ x s) := by gcongr
        _ = (ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε)) * κ x s := by ring
        _ = κ x s := by rw [hinv, one_mul]
  have hkl_σ : ∀ σ : Fin d → Bool,
      klDiv (κ (boolSignVec σ)) Q ≤ ENNReal.ofReal (min ε ((Real.exp ε - 1) ^ 2)) := fun σ ↦ by
    have h1 : klDiv (κ (boolSignVec σ)) Q ≤ ENNReal.ofReal ε := by
      simpa [Real.log_exp] using klDiv_le_of_le_smul (Real.exp_pos ε) (hκ_le (boolSignVec σ))
    have hac : κ (boolSignVec σ) ≪ Q := absolutelyContinuous_of_le_smul (hκ_le (boolSignVec σ))
    have hchi : chiSqDiv (κ (boolSignVec σ)) Q ≤ ENNReal.ofReal ((Real.exp ε - 1) ^ 2) := by
      rw [chiSqDiv_of_ac hac]
      calc ∫⁻ y, ENNReal.ofReal ((((κ (boolSignVec σ)).rnDeriv Q y).toReal - 1) ^ 2) ∂Q
          ≤ ∫⁻ _y, ENNReal.ofReal ((Real.exp ε - 1) ^ 2) ∂Q := lintegral_mono_ae (by
            filter_upwards [rnDeriv_ae_le_of_le_smul (hκ_le (boolSignVec σ)),
              rnDeriv_ae_ge_of_smul_le hac (hQ_le (boolSignVec σ)),
              (κ (boolSignVec σ)).rnDeriv_lt_top Q] with y hup hlo htop
            refine ENNReal.ofReal_le_ofReal ?_
            have hup' : ((κ (boolSignVec σ)).rnDeriv Q y).toReal ≤ Real.exp ε :=
              ((ENNReal.toReal_le_toReal htop.ne ENNReal.ofReal_ne_top).2 hup).trans_eq
                (ENNReal.toReal_ofReal (Real.exp_pos _).le)
            have hlo' : Real.exp (-ε) ≤ ((κ (boolSignVec σ)).rnDeriv Q y).toReal :=
              (ENNReal.toReal_ofReal (Real.exp_pos _).le).symm.trans_le
                ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htop.ne).2 hlo)
            have hexp_symm : 1 - Real.exp ε ≤ Real.exp (-ε) - 1 := by
              have hpos : 0 < Real.exp ε := Real.exp_pos ε
              have h1exp : 1 ≤ Real.exp ε := Real.one_le_exp hε
              rw [Real.exp_neg ε]
              have hmul : 2 * Real.exp ε ≤ Real.exp ε * Real.exp ε + 1 := by
                nlinarith [sq_nonneg (Real.exp ε - 1)]
              calc 1 - Real.exp ε = (Real.exp ε - Real.exp ε * Real.exp ε) / Real.exp ε := by
                    field_simp [hpos.ne']
                _ ≤ (1 - Real.exp ε) / Real.exp ε :=
                    div_le_div_of_nonneg_right (by linarith [h1exp]) hpos.le
                _ = (Real.exp ε)⁻¹ - 1 := by field_simp [hpos.ne']
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.2 ⟨by linarith, by linarith⟩) 2)
        _ = ENNReal.ofReal ((Real.exp ε - 1) ^ 2) := by simp
    rw [ENNReal.ofReal_min]; exact le_min h1 ((klDiv_le_chiSqDiv _ _).trans hchi)
  rw [mutualInfo_compProd_signBiasPi κ hδ u]
  calc ∑ σ : Fin d → Bool, ν {boolSignVec σ} * klDiv (κ (boolSignVec σ)) Q
      ≤ ∑ σ : Fin d → Bool, ν {boolSignVec σ} * ENNReal.ofReal (min ε ((Real.exp ε - 1) ^ 2)) :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (hkl_σ σ) _
    _ = (∑ σ : Fin d → Bool, ν {boolSignVec σ}) * ENNReal.ofReal (min ε ((Real.exp ε - 1) ^ 2)) :=
        (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal (min ε ((Real.exp ε - 1) ^ 2)) := by
        have hsum1 : ∑ σ : Fin d → Bool, ν {boolSignVec σ} = 1 := by
          have hu := congrArg (fun m : Measure (Fin d → ℝ) ↦ m Set.univ)
            (signBiasPi_eq_sum_dirac δ u)
          simpa [measure_univ, sum_apply] using hu.symm
        rw [hsum1, one_mul]

/-- **`ε`-LDP SDPI** over an arbitrary measurable space `Ω`. -/
theorem sum_klDiv_comp_signBiasPi_flip_le_of_ratio_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (κ : Kernel (Fin d → ℝ) Ω) [IsMarkovKernel κ] {δ ε : ℝ} (hδ : |δ| < 1) (hε : 0 ≤ ε)
    (hldp : ∀ x x' : Fin d → ℝ, κ x ≤ ENNReal.ofReal (Real.exp ε) • κ x')
    (u : Fin d → Bool) :
    ∑ j : Fin d, klDiv (κ ∘ₘ signBiasPi d δ (hypercubeFlip u j)) (κ ∘ₘ signBiasPi d δ u) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / (1 - δ ^ 2) ^ 2) * min ε ((Real.exp ε - 1) ^ 2)) :=
  (sum_klDiv_comp_signBiasPi_flip_le κ hδ u).trans ((mul_le_mul_right
    (mutualInfo_compProd_signBiasPi_le_of_ratio_le κ hδ hε hldp u) _).trans_eq
    (ENNReal.ofReal_mul (by positivity)).symm)

end SDPI

end InformationTheory
