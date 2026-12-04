module

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.Statistics.MultipleTesting.PRDS

import Mathlib.Tactic.FinCases

/-!
# Simes's Inequality, Hommel's Factor, and All-Resolutions Inference Envelopes

Reusable multiple testing theory for the Simes linear-template reference family, Simes's global
null inequality under Positive Regression Dependence on a Subset (`IsPRDSOn`), exact Simes
equality under mutual independence (`iIndepFun`), Hommel's factor `h(α)`, Goeman's step-down
Simes inequality (Lemma 2), and simultaneous post-hoc false discovery proportion (`FDP`)
confidence envelopes via Simes's bound and All-Resolutions Inference (`ARI`):

1. **Linear-template reference family & Simes bound**: `Statistics.simesRefSet`,
   `Statistics.simesBound`, `Statistics.simesBound_eq_jerBound`, `Statistics.simesBound_eq_inf'`.
2. **Simes's inequality & equality**: `Statistics.simes_inequality_of_isPRDSOn` (`IsPRDSOn` +
   super-uniformity on `[0, 1]`) and `Statistics.simes_equality_of_iIndepFun` (`iIndepFun` +
   `[0, 1]`-uniformity).
3. **Hommel's factor & Goeman's Lemma 2**: `Statistics.hommelFactor`,
   `Statistics.exists_orderStatistic_le_of_hommelFactor_lt`, and
   `Statistics.stepDownSimes_inequality_of_isPRDSOn`.
4. **All-Resolutions Inference (`ARI`) & `FDP` envelopes**: `Statistics.ariRefSet`,
   `Statistics.ariBound`, `Statistics.ariBound_le_simesBound`,
   `Statistics.isConfidenceEnvelope_simesBound_of_isPRDSOn`, and
   `Statistics.isConfidenceEnvelope_ariBound_of_isPRDSOn`.
5. **Witnesses**: `Statistics.simesHommelUniformWitness` (`Fin 2`) and
   `Statistics.ariBound_strictly_lt_simesBound_witness` (`Fin 3`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Linear-template reference sets and Simes post-hoc bound -/

section SimesReferenceFamily

variable {ι : Type*}

/-- Linear-template reference set `R_k(λ) = {i : ι | p i ≤ λ * k / #ι}`. -/
noncomputable def simesRefSet [Fintype ι] (lam : ℝ) (p : ι → ℝ) (k : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ p i ≤ lam * (k : ℝ) / (Fintype.card ι : ℝ)

theorem simesRefSet_def [Fintype ι] (lam : ℝ) (p : ι → ℝ) (k : ℕ) :
    simesRefSet lam p k = @Finset.filter ι
      (fun i ↦ p i ≤ lam * (k : ℝ) / (Fintype.card ι : ℝ)) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_simesRefSet_iff [Fintype ι] (lam : ℝ) (p : ι → ℝ) (k : ℕ) (i : ι) :
    i ∈ simesRefSet lam p k ↔ p i ≤ lam * (k : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  simp [simesRefSet_def]

theorem simesRefSet_eq_filter_bhThreshold [Fintype ι] (lam : ℝ) (p : ι → ℝ) (k : ℕ) :
    simesRefSet lam p k =
      @Finset.filter ι (fun i ↦ p i ≤ bhThreshold ι lam k) (Classical.decPred _) Finset.univ := by
  ext i; rw [mem_simesRefSet_iff, Finset.mem_filter]; simp [bhThreshold_def]

theorem simesRefSet_mono_index [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam) (p : ι → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : simesRefSet lam p k₁ ⊆ simesRefSet lam p k₂ := fun _ hi ↦
  (mem_simesRefSet_iff _ _ _ _).mpr (((mem_simesRefSet_iff _ _ _ _).mp hi).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hlam)
      (Nat.cast_nonneg _)))

theorem simesRefSet_mono_level [Fintype ι] {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (p : ι → ℝ) (k : ℕ) : simesRefSet lam₁ p k ⊆ simesRefSet lam₂ p k := fun _ hi ↦
  (mem_simesRefSet_iff _ _ _ _).mpr (((mem_simesRefSet_iff _ _ _ _).mp hi).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)))

theorem simesRefSet_anti_pvalues [Fintype ι] (lam : ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i)
    (k : ℕ) : simesRefSet lam q k ⊆ simesRefSet lam p k := fun i hi ↦
  (mem_simesRefSet_iff _ _ _ _).mpr ((hpq i).trans ((mem_simesRefSet_iff _ _ _ _).mp hi))

theorem isForestStructured_simesRefSet [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ι → ℝ) :
    IsForestStructured (fun k : Fin (Fintype.card ι) ↦ simesRefSet lam p (k + 1)) := by
  rw [isForestStructured_def]; intro k₁ k₂
  rcases le_total k₁.1 k₂.1 with hle | hle
  · exact Or.inr (Or.inl (Finset.inter_eq_left.mpr
      (simesRefSet_mono_index hlam p (Nat.succ_le_succ hle))))
  · exact Or.inr (Or.inr (Finset.inter_eq_right.mpr
      (simesRefSet_mono_index hlam p (Nat.succ_le_succ hle))))

theorem measurable_simesRefSet {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι] (lam : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) (k : ℕ) :
    Measurable fun x ↦ simesRefSet lam (fun i ↦ P i x) k := by
  rw [measurable_finset_iff]; intro i; refine measurableSet_setOfPred.mp ?_
  simpa only [mem_simesRefSet_iff] using measurableSet_le (hP i) measurable_const

/-- Simes post-hoc false-discovery bound `simesBound lam p S` at scale `lam`. -/
noncomputable def simesBound [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (p : ι → ℝ) (S : Finset ι) : ℕ :=
  dbnrBound (fun k : Fin (Fintype.card ι) ↦ simesRefSet lam p (k + 1)) (fun k ↦ (k : ℕ)) S

theorem simesBound_def [Fintype ι] [DecidableEq ι] (lam : ℝ) (p : ι → ℝ) (S : Finset ι) :
    simesBound lam p S = dbnrBound
      (fun k : Fin (Fintype.card ι) ↦ simesRefSet lam p (k + 1)) (fun k ↦ (k : ℕ)) S := rfl

theorem simesBound_eq_jerBound [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ι → ℝ) (S : Finset ι) : simesBound lam p S =
      jerBound (fun k : Fin (Fintype.card ι) ↦ simesRefSet lam p (k + 1)) (fun k ↦ (k : ℕ)) S :=
  (jerBound_eq_dbnrBound_of_isForestStructured (isForestStructured_simesRefSet hlam p) _ S).symm

theorem simesBound_le_add [Fintype ι] [DecidableEq ι] (lam : ℝ) (p : ι → ℝ) (S : Finset ι)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) :
    simesBound lam p S ≤ #(S \ simesRefSet lam p k) + (k - 1) := by
  let k₀ : Fin (Fintype.card ι) := ⟨k - 1, by omega⟩
  have hk_eq : k₀.1 + 1 = k := by simp [k₀]; omega
  have hle := dbnrBound_le_sum_add_card_sdiff
    (fun j : Fin (Fintype.card ι) ↦ simesRefSet lam p (j + 1)) (fun j ↦ (j : ℕ)) S {k₀}
  have hbi : ({k₀} : Finset (Fin (Fintype.card ι))).biUnion
      (fun j ↦ simesRefSet lam p (j + 1)) = simesRefSet lam p k := by ext i; simp [hk_eq]
  rw [Finset.sum_singleton, hbi] at hle; dsimp only [k₀] at hle; rw [simesBound_def]; omega

/-- Closed-form minimum characterization:
`simesBound lam p S = min_{1 ≤ k ≤ #ι} (#(S \ simesRefSet lam p k) + (k - 1))`. -/
theorem simesBound_eq_inf' [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {lam : ℝ} (hlam : 0 ≤ lam) (p : ι → ℝ) (S : Finset ι) :
    simesBound lam p S = (Finset.Icc 1 (Fintype.card ι)).inf'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩⟩
        fun k ↦ #(S \ simesRefSet lam p k) + (k - 1) := by
  have hne : (Finset.Icc 1 (Fintype.card ι)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk, hEq⟩ :=
      Finset.exists_mem_eq_inf' hne fun k ↦ #(S \ simesRefSet lam p k) + (k - 1)
    rw [Finset.mem_Icc] at hk; exact (simesBound_le_add lam p S hk.1 hk.2).trans_eq hEq.symm
  · rw [simesBound_def, dbnrBound_eq_inf'_sum_add_card_sdiff, Finset.le_inf'_iff]
    intro Q _
    by_cases hQ : Q.Nonempty
    · set kmax := Q.max' hQ
      have hinf_le := Finset.inf'_le (fun k ↦ #(S \ simesRefSet lam p k) + (k - 1))
        (Finset.mem_Icc.mpr ⟨by omega, kmax.isLt⟩ : kmax.1 + 1 ∈ Finset.Icc 1 (Fintype.card ι))
      have hbi_sub : Q.biUnion (fun k : Fin (Fintype.card ι) ↦ simesRefSet lam p (k + 1)) ⊆
          simesRefSet lam p (kmax.1 + 1) := fun i hi ↦ by
        obtain ⟨k, hkQ, hik⟩ := Finset.mem_biUnion.mp hi
        exact simesRefSet_mono_index hlam p
          (Nat.succ_le_succ (Fin.le_def.mp (Finset.le_max' Q k hkQ))) hik
      have hcard_le :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hbi_sub)
      have hsum_le : kmax.1 ≤ ∑ k ∈ Q, (k : ℕ) := Finset.single_le_sum
        (f := fun k : Fin (Fintype.card ι) ↦ (k : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.max'_mem Q hQ)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hQ; subst hQ
      simp only [Finset.sum_empty, Finset.biUnion_empty, Finset.sdiff_empty, zero_add]
      have hinf_le := Finset.inf'_le (fun k ↦ #(S \ simesRefSet lam p k) + (k - 1))
        (Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩ : (1 : ℕ) ∈ Finset.Icc 1 (Fintype.card ι))
      have hsdiff_le : #(S \ simesRefSet lam p 1) ≤ #S := Finset.card_le_card Finset.sdiff_subset
      omega

@[simp]
theorem simesBound_empty [Fintype ι] [DecidableEq ι] (lam : ℝ) (p : ι → ℝ) :
    simesBound lam p ∅ = 0 := by rw [simesBound_def, dbnrBound_empty]

theorem simesBound_le_card [Fintype ι] [DecidableEq ι] (lam : ℝ) (p : ι → ℝ) (S : Finset ι) :
    simesBound lam p S ≤ #S := by rw [simesBound_def]; exact dbnrBound_le_card _ _ S

theorem isCardBounded_simesBound [Fintype ι] [DecidableEq ι] (lam : ℝ) (p : ι → ℝ) :
    IsCardBounded (simesBound lam p) := simesBound_le_card lam p

theorem simesBound_mono_set [Fintype ι] [DecidableEq ι] (lam : ℝ) (p : ι → ℝ)
    {S T : Finset ι} (hST : S ⊆ T) : simesBound lam p S ≤ simesBound lam p T := by
  rw [simesBound_def, simesBound_def]; exact dbnrBound_mono _ _ hST

private theorem simesBound_le_of_refSet_subset [Fintype ι] [DecidableEq ι]
    {lam₁ lam₂ : ℝ} {p₁ p₂ : ι → ℝ}
    (hsub : ∀ k, simesRefSet lam₂ p₂ (k + 1) ⊆ simesRefSet lam₁ p₁ (k + 1))
    (S : Finset ι) : simesBound lam₁ p₁ S ≤ simesBound lam₂ p₂ S := by
  rw [simesBound_def, simesBound_def, dbnrBound_eq_inf'_sum_add_card_sdiff,
    dbnrBound_eq_inf'_sum_add_card_sdiff, Finset.le_inf'_iff]
  intro Q _
  refine (Finset.inf'_le (fun P : Finset (Fin (Fintype.card ι)) ↦
    (∑ k ∈ P, (k : ℕ)) + #(S \ P.biUnion fun k ↦ simesRefSet lam₁ p₁ (k + 1)))
    (Finset.mem_univ Q)).trans (Nat.add_le_add_left (Finset.card_le_card
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) fun i hi ↦ ?_)) _)
  obtain ⟨k, hkQ, hik⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨k, hkQ, hsub k hik⟩

theorem simesBound_anti_level [Fintype ι] [DecidableEq ι]
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (p : ι → ℝ) (S : Finset ι) :
    simesBound lam₂ p S ≤ simesBound lam₁ p S :=
  simesBound_le_of_refSet_subset (fun k ↦ simesRefSet_mono_level hlam p (k + 1)) S

theorem simesBound_mono_pvalues [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) (S : Finset ι) :
    simesBound lam p S ≤ simesBound lam q S :=
  simesBound_le_of_refSet_subset (fun k ↦ simesRefSet_anti_pvalues lam hpq (k + 1)) S

end SimesReferenceFamily

/-! ### Simes's inequality under PRDS and exact equality under independence -/

section SimesInequality

private theorem ae_nonneg_of_superUniform {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ}
    (hU : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u) : ∀ᵐ x ∂μ, 0 ≤ U x := by
  have h0 : μ.real {x | U x ≤ 0} = 0 :=
    le_antisymm (hU 0 ⟨le_rfl, zero_le_one⟩) MeasureTheory.measureReal_nonneg
  have hlt : ∀ᵐ x ∂μ, 0 < U x := by
    rw [ae_iff, show {x | ¬ 0 < U x} = {x | U x ≤ 0} by ext x; simp [not_lt]]
    exact (measureReal_eq_zero_iff).mp h0
  exact hlt.mono fun _ hx ↦ hx.le

private theorem orderStatistic_mono_fun {ι α : Type*} [Fintype ι] [LinearOrder α]
    (k : Fin (Fintype.card ι)) {f g : ι → α} (hfg : ∀ i, f i ≤ g i) :
    Fintype.orderStatistic k f ≤ Fintype.orderStatistic k g := by
  rw [Fintype.orderStatistic_le_iff]
  refine ((Fintype.orderStatistic_le_iff k g (Fintype.orderStatistic k g)).mp le_rfl).trans_le
    (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hfg i).trans hi

/-- Measurability of `x ↦ Fintype.orderStatistic k (P · x)` for measurable coordinates `P`. -/
theorem measurable_orderStatistic {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (k : Fin (Fintype.card ι)) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ Fintype.orderStatistic k (fun i ↦ P i x) := by
  rw [show (fun x ↦ Fintype.orderStatistic k (fun i ↦ P i x)) = TauCeti.orderStatistic k ∘
      fun x (j : Fin (Fintype.card ι)) ↦ P ((Fintype.equivFin ι).symm j) x from
    funext fun x ↦ Fintype.orderStatistic_def k (fun i ↦ P i x)]
  exact (TauCeti.measurable_orderStatistic k).comp
    (Measurable.of_eval fun j ↦ hP ((Fintype.equivFin ι).symm j))

/-- The Simes event `∃ k, p_{(k)} ≤ α * (k + 1) / #ι` holds iff `bhCount α p > 0`. -/
theorem exists_orderStatistic_le_iff_bhCount_pos {ι : Type*} [Fintype ι] (α : ℝ) (p : ι → ℝ) :
    (∃ k : Fin (Fintype.card ι),
        Fintype.orderStatistic k p ≤ α * ((k : ℕ) + 1 : ℝ) / (Fintype.card ι : ℝ)) ↔
      0 < bhCount α p := by
  classical
  constructor
  · rintro ⟨k, hk⟩; rw [Fintype.orderStatistic_le_iff] at hk
    have hle := le_stepUpCount_of_le_card_filter (bhThreshold ι α) p (by omega) k.isLt
      (by simpa [bhThreshold_def] using hk)
    rw [bhCount_def]; omega
  · intro hpos; rw [bhCount_def] at hpos
    have hle_card := stepUpCount_le_card (bhThreshold ι α) p
    have hfilt := stepUpCount_le_card_filter_of_pos (bhThreshold ι α) p hpos
    let k : Fin (Fintype.card ι) := ⟨stepUpCount (bhThreshold ι α) p - 1, by omega⟩
    refine ⟨k, (Fintype.orderStatistic_le_iff k p _).mpr ?_⟩
    have hcast : ((stepUpCount (bhThreshold ι α) p : ℕ) : ℝ) = ((k : ℕ) + 1 : ℝ) := by
      exact_mod_cast (by dsimp [k]; omega : stepUpCount (bhThreshold ι α) p = (k : ℕ) + 1)
    rw [bhThreshold_def, hcast] at hfilt
    exact (by dsimp [k]; omega : (k : ℕ) < stepUpCount (bhThreshold ι α) p).trans_le hfilt

/-- Expected Benjamini--Hochberg FDP under the global null equals the Simes event probability. -/
theorem integral_bh_fdp_univ_eq_measureReal_simes {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ Finset.univ) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1 ∂μ =
      μ.real {x | ∃ k : Fin (Fintype.card ι),
        Fintype.orderStatistic k (fun i ↦ P i x) ≤
          α * ((k : ℕ) + 1 : ℝ) / (Fintype.card ι : ℝ)} := by
  have hset_meas : MeasurableSet {x | 0 < bhCount α (fun i ↦ P i x)} :=
    measurableSet_lt measurable_const (measurable_bhCount α hP)
  have h_eq_ind : (fun x ↦ (#(bhRejectionSet α (fun i ↦ P i x) ∩ Finset.univ) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1) =
      {x | 0 < bhCount α (fun i ↦ P i x)}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; rw [Finset.inter_univ, card_bhRejectionSet hα]
    by_cases h0 : bhCount α (fun i ↦ P i x) = 0
    · simp [h0]
    · have hpos : 0 < bhCount α (fun i ↦ P i x) := Nat.pos_of_ne_zero h0
      have h1 : (1 : ℝ) ≤ (bhCount α (fun i ↦ P i x) : ℝ) := by exact_mod_cast hpos
      simp [hpos, max_eq_left h1, div_self (by positivity : (bhCount α (fun i ↦ P i x) : ℝ) ≠ 0)]
  have hset_eq : {x | ∃ k : Fin (Fintype.card ι), Fintype.orderStatistic k (fun i ↦ P i x) ≤
        α * ((k : ℕ) + 1 : ℝ) / (Fintype.card ι : ℝ)} = {x | 0 < bhCount α (fun i ↦ P i x)} :=
    Set.ext fun x ↦ exists_orderStatistic_le_iff_bhCount_pos α (fun i ↦ P i x)
  rw [h_eq_ind, integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one, hset_eq]

private theorem monotoneOn_cond_of_nonneg {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {I₀ : Set ι} {P : ι → 𝒳 → ℝ}
    (hPRDS : IsPRDSOn I₀ P μ) {i : ι} (hi : i ∈ I₀) (hP_meas : ∀ j, Measurable (P j))
    (hP_nn : ∀ᵐ x ∂μ, 0 ≤ P i x)
    {D : Set (ι → ℝ)} (hD_up : IsUpperSet D) (hD_meas : MeasurableSet D) :
    MonotoneOn (fun u ↦ (μ[|{x | P i x ≤ u}]).real {x | (fun j ↦ P j x) ∈ D})
      (Set.Icc (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hu₁₂
  by_cases hμ₁ : μ {x | P i x ≤ u₁} = 0
  · simp only [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hμ₁, measureReal_zero_apply]
    exact MeasureTheory.measureReal_nonneg
  · rcases eq_or_lt_of_le hu₁₂ with rfl | _
    · exact le_rfl
    · let E : Set 𝒳 := {x | (fun j ↦ P j x) ∈ D}
      have hE_meas : MeasurableSet E := hD_meas.preimage (Measurable.of_eval hP_meas)
      let S₁ : Set 𝒳 := {x | P i x ≤ u₁}; let S₂ : Set 𝒳 := {x | P i x ≤ u₂}
      let S₁₂ : Set 𝒳 := {x | u₁ < P i x ∧ P i x ≤ u₂}
      have hS₁_meas : MeasurableSet S₁ := measurableSet_le (hP_meas i) measurable_const
      have hS₂_meas : MeasurableSet S₂ := measurableSet_le (hP_meas i) measurable_const
      have hS₁₂_meas : MeasurableSet S₁₂ :=
        (measurableSet_lt measurable_const (hP_meas i)).inter hS₂_meas
      have hμ₂ : μ S₂ ≠ 0 := fun h0 ↦ hμ₁ (measure_mono_null (fun _ hx ↦ hx.trans hu₁₂) h0)
      obtain ⟨κ, _, _, hκ_disint, hκ_mono⟩ := hPRDS i hi
      let ν : Measure ℝ := Measure.map (P i) μ
      have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t :=
        (ae_map_iff (hP_meas i).aemeasurable measurableSet_Ici).mpr hP_nn
      have hκ_le_Iic : μ.real (S₁ ∩ E) ≤ (κ u₁).real D * μ.real S₁ := by
        have h_ae : ∀ᵐ t ∂ν, t ∈ Set.Iic u₁ → κ t D ≤ κ u₁ D := by
          filter_upwards [hν_nn] with t ht0 ht_le
          rw [← ofReal_measureReal (measure_ne_top (κ t) D),
            ← ofReal_measureReal (measure_ne_top (κ u₁) D)]
          exact ENNReal.ofReal_le_ofReal
            (hκ_mono hD_up hD_meas ⟨ht0, ht_le.trans hu₁.2⟩ hu₁ ht_le)
        have hle : μ (S₁ ∩ E) ≤ κ u₁ D * μ S₁ := by
          calc μ (S₁ ∩ E) = ∫⁻ t in Set.Iic u₁, κ t D ∂ν := hκ_disint measurableSet_Iic hD_meas
            _ ≤ ∫⁻ _ in Set.Iic u₁, κ u₁ D ∂ν := setLIntegral_mono_ae' measurableSet_Iic h_ae
            _ = κ u₁ D * μ S₁ := by
                rw [setLIntegral_const, Measure.map_apply (hP_meas i) measurableSet_Iic]; rfl
        simpa only [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono
          (ENNReal.mul_ne_top (measure_ne_top (κ u₁) D) (measure_ne_top μ S₁)) hle
      have hκ_le_Ioc : (κ u₁).real D * μ.real S₁₂ ≤ μ.real (S₁₂ ∩ E) := by
        have h_ae : ∀ᵐ t ∂ν, t ∈ Set.Ioc u₁ u₂ → κ u₁ D ≤ κ t D := by
          filter_upwards with t ht_ioc
          rw [← ofReal_measureReal (measure_ne_top (κ u₁) D),
            ← ofReal_measureReal (measure_ne_top (κ t) D)]
          exact ENNReal.ofReal_le_ofReal (hκ_mono hD_up hD_meas hu₁
            ⟨hu₁.1.trans ht_ioc.1.le, ht_ioc.2.trans hu₂.2⟩ ht_ioc.1.le)
        have hle : κ u₁ D * μ S₁₂ ≤ μ (S₁₂ ∩ E) := by
          calc κ u₁ D * μ S₁₂ = ∫⁻ _ in Set.Ioc u₁ u₂, κ u₁ D ∂ν := by
                rw [setLIntegral_const, Measure.map_apply (hP_meas i) measurableSet_Ioc]; rfl
            _ ≤ ∫⁻ t in Set.Ioc u₁ u₂, κ t D ∂ν := setLIntegral_mono_ae' measurableSet_Ioc h_ae
            _ = μ (S₁₂ ∩ E) := (hκ_disint measurableSet_Ioc hD_meas).symm
        simpa only [Measure.real, ENNReal.toReal_mul] using
          ENNReal.toReal_mono (measure_ne_top μ _) hle
      have hcross : μ.real (S₁ ∩ E) * μ.real S₁₂ ≤ μ.real (S₁₂ ∩ E) * μ.real S₁ := by
        calc μ.real (S₁ ∩ E) * μ.real S₁₂ ≤ ((κ u₁).real D * μ.real S₁) * μ.real S₁₂ :=
              mul_le_mul_of_nonneg_right hκ_le_Iic MeasureTheory.measureReal_nonneg
          _ = μ.real S₁ * ((κ u₁).real D * μ.real S₁₂) := by ring
          _ ≤ μ.real S₁ * μ.real (S₁₂ ∩ E) :=
              mul_le_mul_of_nonneg_left hκ_le_Ioc MeasureTheory.measureReal_nonneg
          _ = μ.real (S₁₂ ∩ E) * μ.real S₁ := mul_comm _ _
      have hdisjS : Disjoint S₁ S₁₂ :=
        Set.disjoint_left.mpr fun _ hx₁ hx₁₂ ↦ not_lt.mpr hx₁ hx₁₂.1
      have hunionS : S₂ = S₁ ∪ S₁₂ := by
        ext x; simp only [S₂, S₁, S₁₂, Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨fun hx2 ↦ (le_or_gt (P i x) u₁).imp id fun hx1 ↦ ⟨hx1, hx2⟩,
          fun h ↦ h.elim (fun hx1 ↦ hx1.trans hu₁₂) fun hx ↦ hx.2⟩
      have hS₂_add : μ.real S₂ = μ.real S₁ + μ.real S₁₂ :=
        hunionS ▸ measureReal_union hdisjS hS₁₂_meas
      have hSE₂_add : μ.real (S₂ ∩ E) = μ.real (S₁ ∩ E) + μ.real (S₁₂ ∩ E) := by
        rw [show S₂ ∩ E = (S₁ ∩ E) ∪ (S₁₂ ∩ E) by rw [hunionS, Set.union_inter_distrib_right],
          measureReal_union (hdisjS.mono Set.inter_subset_left Set.inter_subset_left)
            (hS₁₂_meas.inter hE_meas)]
      have hcond_eq {S : Set 𝒳} (hS : MeasurableSet S) :
          (μ[|S]).real E = μ.real (S ∩ E) / μ.real S := by
        simp only [Measure.real, ProbabilityTheory.cond_apply hS, ENNReal.toReal_mul,
          ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
      have hp₁_pos : 0 < μ.real S₁ := ENNReal.toReal_pos hμ₁ (measure_ne_top μ S₁)
      have hp₂_pos : 0 < μ.real S₂ := ENNReal.toReal_pos hμ₂ (measure_ne_top μ S₂)
      change (μ[|S₁]).real E ≤ (μ[|S₂]).real E
      rw [hcond_eq hS₁_meas, hcond_eq hS₂_meas, div_le_div_iff₀ hp₁_pos hp₂_pos, hS₂_add, hSE₂_add]
      linarith

private theorem telescoping_Icc_sub {q : ℕ → ℕ → ℝ} {k₀ m : ℕ} (hm : k₀ ≤ m)
    (hstep : ∀ k, k₀ ≤ k → k < m → q k k ≤ q (k + 1) k) :
    ∑ k ∈ Finset.Icc k₀ m, (q k k - q k (k - 1)) ≤ q m m - q k₀ (k₀ - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc k₀ (m + 1) = insert (m + 1) (Finset.Icc k₀ m) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ih' := ih fun k hk hkm ↦ hstep k hk (Nat.lt_succ_of_lt hkm)
    have hs := hstep m hm (Nat.lt_succ_self m)
    simp only [Nat.add_sub_cancel]; linarith

private theorem simes_coord_integral_le_aux {κ ι 𝒳 : Type*} [Fintype κ] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] [Nonempty κ]
    (f : κ → ι) (I₀ : Set ι) (hf_mem : ∀ j : κ, f j ∈ I₀)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : IsPRDSOn I₀ P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) (i : κ) :
    ∫ x, (if 0 < bhCount α (fun j : κ ↦ P (f j) x) ∧
        P (f i) x ≤ bhThreshold κ α (bhCount α (fun j : κ ↦ P (f j) x))
        then ((bhCount α (fun j : κ ↦ P (f j) x) : ℝ))⁻¹ else 0) ∂μ ≤
      α / (Fintype.card κ : ℝ) := by
  classical
  let m := Fintype.card κ
  have hm_pos : 0 < m := Fintype.card_pos
  let q : κ → 𝒳 → ℝ := fun j x ↦ P (f j) x
  have hq_meas : ∀ j : κ, Measurable (q j) := fun j ↦ hP_meas (f j)
  let K : 𝒳 → ℕ := fun x ↦ bhCount α (fun j ↦ q j x)
  have hK_meas : Measurable K := measurable_bhCount α hq_meas
  let u : ℕ → ℝ := fun k ↦ bhThreshold κ α k
  let S : ℕ → Set 𝒳 := fun k ↦ {x | P (f i) x ≤ u k}
  let A : ℕ → Set 𝒳 := fun k ↦ {x | K x ≤ k}
  have hS_meas (k : ℕ) : MeasurableSet (S k) := measurableSet_le (hP_meas (f i)) measurable_const
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_le hK_meas measurable_const
  have hA_mono {a b : ℕ} (hab : a ≤ b) : A a ⊆ A b := fun _ hx ↦ hx.trans hab
  let term : ℕ → 𝒳 → ℝ := fun k ↦ {x | K x = k ∧ x ∈ S k}.indicator (fun _ ↦ (k : ℝ)⁻¹)
  have hterm_meas (k : ℕ) : MeasurableSet {x | K x = k ∧ x ∈ S k} :=
    (measurableSet_eq_fun hK_meas measurable_const).inter (hS_meas k)
  have hf_eq : (fun x ↦ if 0 < K x ∧ P (f i) x ≤ u (K x) then ((K x : ℝ))⁻¹ else 0) =
      fun x ↦ ∑ k ∈ Finset.Icc 1 m, term k x := by
    ext x
    by_cases hcond : 0 < K x ∧ P (f i) x ≤ u (K x)
    · have hmem : K x ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hcond.1, stepUpCount_le_card _ _⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        Finset.sum_eq_single (K x) (fun k _ hne ↦ by simp [term, hne.symm])
          (fun hnot ↦ absurd hmem hnot)]
      simp [term, S, hcond.2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), Finset.sum_eq_zero]
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp only [term, Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, and_imp]
      rintro rfl hxS; exact absurd ⟨hk1, hxS⟩ hcond
  have h_sum_int : ∫ x, (if 0 < K x ∧ P (f i) x ≤ u (K x) then ((K x : ℝ))⁻¹ else 0) ∂μ =
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (μ.real (S k ∩ A k) - μ.real (S k ∩ A (k - 1))) := by
    rw [hf_eq, MeasureTheory.integral_finsetSum _ fun k _ ↦
      Integrable.indicator (integrable_const _) (hterm_meas k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [integral_indicator (hterm_meas k), setIntegral_const, smul_eq_mul, mul_comm]
    have hset_eq : {x | K x = k ∧ x ∈ S k} = (S k ∩ A k) \ (S k ∩ A (k - 1)) := by
      ext x
      have hiff : K x = k ↔ K x ≤ k ∧ ¬ K x ≤ k - 1 := by omega
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, A, S, hiff]
      tauto
    rw [hset_eq, measureReal_sdiff (Set.inter_subset_inter_right _ (hA_mono (Nat.sub_le k 1)))
      ((hS_meas k).inter (hA_meas (k - 1)))]
  rw [h_sum_int]
  have hu_Icc (j : ℕ) (hj : j ≤ m) : u j ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [u, bhThreshold_def, Set.mem_Icc]
    refine ⟨by positivity, (div_le_one (by exact_mod_cast hm_pos)).mpr ?_⟩
    calc α * (j : ℝ) ≤ 1 * (m : ℝ) :=
          mul_le_mul hα₁ (by exact_mod_cast hj) (Nat.cast_nonneg _) zero_le_one
      _ = (m : ℝ) := one_mul _
  let Kpos := (Finset.Icc 1 m).filter fun k ↦ μ (S k) ≠ 0
  by_cases hne : Kpos.Nonempty
  · set k₀ := Kpos.min' hne
    have hk₀_mem := Finset.min'_mem Kpos hne
    have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₀_mem).1).1
    have hk₀_m : k₀ ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₀_mem).1).2
    have hS_ne {k : ℕ} (hk : k₀ ≤ k) : μ (S k) ≠ 0 := fun h0 ↦
      (Finset.mem_filter.mp hk₀_mem).2 (measure_mono_null (fun x (hx : P (f i) x ≤ u k₀) ↦
        hx.trans (monotone_bhThreshold κ hα₀ hk)) h0)
    let Q : ℕ → ℕ → ℝ := fun k j ↦ (μ[|S k]).real (A j)
    have h_split : ∑ k ∈ Finset.Icc 1 m,
          (k : ℝ)⁻¹ * (μ.real (S k ∩ A k) - μ.real (S k ∩ A (k - 1))) =
        ∑ k ∈ Finset.Icc k₀ m, (k : ℝ)⁻¹ * (μ.real (S k ∩ A k) - μ.real (S k ∩ A (k - 1))) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_left hk₀_1) fun k hk hnot ↦ ?_).symm
      have hk_lt : k < k₀ := by rw [Finset.mem_Icc] at hk hnot; omega
      have hμ0 : μ (S k) = 0 := by
        by_contra hne0
        exact absurd (Finset.min'_le Kpos k (Finset.mem_filter.mpr ⟨hk, hne0⟩)) (not_le.mpr hk_lt)
      simp [Measure.real, measure_mono_null Set.inter_subset_left hμ0]
    have h_le_c (k : ℕ) (hk : k ∈ Finset.Icc k₀ m) :
        (k : ℝ)⁻¹ * (μ.real (S k ∩ A k) - μ.real (S k ∩ A (k - 1))) ≤
          (α / (m : ℝ)) * (Q k k - Q k (k - 1)) := by
      have hk_Icc := Finset.mem_Icc.mp hk
      have hk1 : 1 ≤ k := hk₀_1.trans hk_Icc.1
      have hcond_eq (j : ℕ) : μ.real (S k ∩ A j) = μ.real (S k) * Q k j := by
        simp only [Q, Measure.real, ProbabilityTheory.cond_apply (hS_meas k), ENNReal.toReal_mul,
          ENNReal.toReal_inv]
        rw [mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨hS_ne hk_Icc.1, measure_ne_top μ _⟩)]
      rw [hcond_eq k, hcond_eq (k - 1), ← mul_sub, ← mul_assoc]
      have hSk_le : (k : ℝ)⁻¹ * μ.real (S k) ≤ α / (m : ℝ) := by
        have hle :=
          (hP_unif (f i) (hf_mem i) (u k) (hu_Icc k hk_Icc.2)).trans_eq (bhThreshold_def κ α k)
        calc (k : ℝ)⁻¹ * μ.real (S k) ≤ (k : ℝ)⁻¹ * (α * (k : ℝ) / (m : ℝ)) := by gcongr
          _ = α / (m : ℝ) := by field_simp [show (k : ℝ) ≠ 0 by positivity]
      exact mul_le_mul_of_nonneg_right hSk_le
        (sub_nonneg.mpr (measureReal_mono (hA_mono (Nat.sub_le k 1))))
    have hstep (k : ℕ) (_ : k₀ ≤ k) (hkm : k < m) : Q k k ≤ Q (k + 1) k := by
      let D : Set (ι → ℝ) := {p : ι → ℝ | (bhCount α (fun j : κ ↦ p (f j)) : ℝ) < (k + 1 : ℝ)}
      have hD_up : IsUpperSet D := fun p p' hpp' (hp : (bhCount α (fun j : κ ↦ p (f j)) : ℝ) < _) ↦
        lt_of_le_of_lt (Nat.cast_le.mpr (bhCount_anti_pvalues α fun j ↦ hpp' (f j))) hp
      have hD_meas : MeasurableSet D := measurableSet_lt
        ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
          (measurable_bhCount α fun j : κ ↦ measurable_pi_apply (f j))) measurable_const
      have hA_eq : A k = {x | (fun j ↦ P j x) ∈ D} := by
        ext x; simp only [A, D, K, q, Set.mem_ofPred_eq]; exact_mod_cast Nat.lt_succ_iff.symm
      simpa only [Q, S, hA_eq] using monotoneOn_cond_of_nonneg hP_prds (hf_mem i) hP_meas
        (ae_nonneg_of_superUniform (hP_unif (f i) (hf_mem i))) hD_up hD_meas
        (hu_Icc k hkm.le) (hu_Icc (k + 1) hkm) (monotone_bhThreshold κ hα₀ (Nat.le_succ k))
    have hprob_m : IsProbabilityMeasure (μ[|S m]) :=
      ProbabilityTheory.cond_isProbabilityMeasure (hS_ne hk₀_m)
    have htel : ∑ k ∈ Finset.Icc k₀ m, (Q k k - Q k (k - 1)) ≤ 1 := by
      have h1 := telescoping_Icc_sub hk₀_m hstep
      have h2 : Q m m ≤ 1 := MeasureTheory.measureReal_le_one
      have h3 : 0 ≤ Q k₀ (k₀ - 1) := MeasureTheory.measureReal_nonneg
      linarith
    calc ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * (μ.real (S k ∩ A k) - μ.real (S k ∩ A (k - 1)))
        = ∑ k ∈ Finset.Icc k₀ m,
            (k : ℝ)⁻¹ * (μ.real (S k ∩ A k) - μ.real (S k ∩ A (k - 1))) := h_split
      _ ≤ ∑ k ∈ Finset.Icc k₀ m, (α / (m : ℝ)) * (Q k k - Q k (k - 1)) :=
            Finset.sum_le_sum h_le_c
      _ = (α / (m : ℝ)) * ∑ k ∈ Finset.Icc k₀ m, (Q k k - Q k (k - 1)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (α / (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left htel (by positivity)
      _ = α / (m : ℝ) := mul_one _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∑ k ∈ Finset.Icc 1 m,
        (k : ℝ)⁻¹ * (μ.real (S k ∩ A k) - μ.real (S k ∩ A (k - 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hμ0 : μ (S k) = 0 := by
        by_contra hne0
        exact Finset.notMem_empty k (hne ▸ Finset.mem_filter.mpr ⟨hk, hne0⟩)
      simp [Measure.real, measure_mono_null Set.inter_subset_left hμ0]
    rw [hzero]; positivity

private theorem simes_inequality_aux {κ ι 𝒳 : Type*} [Fintype κ] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] [Nonempty κ]
    (f : κ → ι) (I₀ : Set ι) (hf_mem : ∀ j : κ, f j ∈ I₀)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : IsPRDSOn I₀ P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    μ.real {x | ∃ k : Fin (Fintype.card κ), Fintype.orderStatistic k (fun j : κ ↦ P (f j) x) ≤
        α * ((k : ℕ) + 1 : ℝ) / (Fintype.card κ : ℝ)} ≤ α := by
  classical
  let q : κ → 𝒳 → ℝ := fun j x ↦ P (f j) x
  have hq_meas : ∀ j : κ, Measurable (q j) := fun j ↦ hP_meas (f j)
  let f_ind : κ → 𝒳 → ℝ := fun i x ↦
    if 0 < bhCount α (fun j ↦ q j x) ∧ P (f i) x ≤ bhThreshold κ α (bhCount α (fun j ↦ q j x))
    then ((bhCount α (fun j ↦ q j x) : ℝ))⁻¹ else 0
  have hf_ind_int (i : κ) : Integrable (f_ind i) μ := by
    have hm_set : MeasurableSet {x | 0 < bhCount α (fun j ↦ q j x) ∧
        P (f i) x ≤ bhThreshold κ α (bhCount α (fun j ↦ q j x))} :=
      (measurableSet_lt measurable_const (measurable_bhCount α hq_meas)).inter
        (measurableSet_le (hP_meas (f i))
          ((Measurable.of_discrete (f := bhThreshold κ α)).comp (measurable_bhCount α hq_meas)))
    have hm : Measurable (f_ind i) := Measurable.ite hm_set
      ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
        (measurable_bhCount α hq_meas)).inv measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by simp only [f_ind]; split_ifs <;> positivity)]
    simp only [f_ind]
    split_ifs with hiR
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hiR.1)
    · exact zero_le_one
  have h_sum_eq : (fun x ↦ (#(bhRejectionSet α (fun j ↦ q j x) ∩ Finset.univ) : ℝ) /
        max (#(bhRejectionSet α (fun j ↦ q j x)) : ℝ) 1) = fun x ↦ ∑ i : κ, f_ind i x := by
    ext x
    have hfilter_eq : bhRejectionSet α (fun j ↦ q j x) ∩ Finset.univ =
        Finset.univ.filter (· ∈ bhRejectionSet α (fun j ↦ q j x)) := by
      rw [Finset.inter_comm, Finset.filter_mem_eq_inter]
    rw [div_eq_mul_inv, hfilter_eq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : i ∈ bhRejectionSet α (fun j ↦ q j x) ↔
        0 < bhCount α (fun j ↦ q j x) ∧
          P (f i) x ≤ bhThreshold κ α (bhCount α (fun j ↦ q j x)) :=
      mem_stepUpSet_iff (bhThreshold κ α) (fun j ↦ q j x) i
    by_cases hi : i ∈ bhRejectionSet α (fun j ↦ q j x)
    · have hmax : max (#(bhRejectionSet α (fun j ↦ q j x)) : ℝ) 1 =
          (bhCount α (fun j ↦ q j x) : ℝ) := by
        rw [card_bhRejectionSet hα₀]; exact max_eq_left (by exact_mod_cast (hmem.mp hi).1)
      simp [f_ind, hi, hmem.mp hi, hmax]
    · simp [f_ind, hi, hmem.not.mp hi]
  calc
    μ.real {x | ∃ k : Fin (Fintype.card κ), Fintype.orderStatistic k (fun j : κ ↦ P (f j) x) ≤
          α * ((k : ℕ) + 1 : ℝ) / (Fintype.card κ : ℝ)}
      = ∫ x, (#(bhRejectionSet α (fun j ↦ q j x) ∩ Finset.univ) : ℝ) /
          max (#(bhRejectionSet α (fun j ↦ q j x)) : ℝ) 1 ∂μ :=
          (integral_bh_fdp_univ_eq_measureReal_simes hα₀ hq_meas).symm
    _ = ∑ i : κ, ∫ x, f_ind i x ∂μ := by
          rw [h_sum_eq, MeasureTheory.integral_finsetSum _ fun i _ ↦ hf_ind_int i]
    _ ≤ ∑ _i : κ, α / (Fintype.card κ : ℝ) := Finset.sum_le_sum fun i _ ↦
          simes_coord_integral_le_aux f I₀ hf_mem hα₀ hα₁ hP_meas hP_prds hP_unif i
    _ = α := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hκ_ne : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          field_simp [hκ_ne]

/-- **Simes's inequality under `IsPRDSOn`.** If `(P : ι → 𝒳 → ℝ)` is measurable, satisfies
`IsPRDSOn (↑I₀) P μ`, and each coordinate `i ∈ I₀` is super-uniform on `[0, 1]`, then for every
`α ∈ [0, 1]`, `μ.real {x | ∃ k, p_{(k : I₀)} ≤ α * (k + 1) / #I₀} ≤ α`. -/
theorem simes_inequality_of_isPRDSOn {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (I₀ : Finset ι) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : IsPRDSOn (↑I₀ : Set ι) P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    μ.real {x | ∃ k : Fin (Fintype.card ↥I₀), Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
        α * ((k : ℕ) + 1 : ℝ) / (#I₀ : ℝ)} ≤ α := by
  by_cases hI₀ : I₀ = ∅
  · subst hI₀
    have hemp : {x | ∃ k : Fin (Fintype.card ↥(∅ : Finset ι)),
        Fintype.orderStatistic k (fun i : ↥(∅ : Finset ι) ↦ P i.1 x) ≤
          α * ((k : ℕ) + 1 : ℝ) / (#(∅ : Finset ι) : ℝ)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun k ↦ Fin.elim0 (k.cast (by simp))
    rw [hemp, measureReal_empty]; exact hα₀
  · have : Nonempty ↥I₀ := (Finset.nonempty_iff_ne_empty.mpr hI₀).coe_sort
    simpa only [Fintype.card_coe] using
      simes_inequality_aux (Subtype.val : ↥I₀ → ι) (↑I₀) (fun j ↦ j.2)
        hα₀ hα₁ hP_meas hP_prds hP_unif

/-- **Exact Simes equality under mutual independence.** If `(P i)_{i ∈ I₀}` are mutually
independent (`iIndepFun`) and uniform on `[0, 1]`, `I₀` is nonempty, and `0 ≤ α ≤ 1`, then
`μ.real {x | ∃ k, p_{(k : I₀)} ≤ α * (k + 1) / #I₀} = α`. -/
theorem simes_equality_of_iIndepFun {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} (I₀ : Finset ι) (hI₀ : I₀.Nonempty) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i ∈ I₀, Measurable (P i))
    (hP_indep : iIndepFun (fun (i : ↥I₀) x ↦ P i.1 x) μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) :
    μ.real {x | ∃ k : Fin (Fintype.card ↥I₀), Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
        α * ((k : ℕ) + 1 : ℝ) / (#I₀ : ℝ)} = α := by
  classical
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  have : Nonempty ↥I₀ := hI₀.coe_sort
  have hint := integral_bh_fdp_eq_of_iIndepFun (Finset.univ : Finset ↥I₀) hα₀ hα₁
    (fun i ↦ hP_meas i.1 i.2) hP_indep (fun i _ ↦ hP_unif i.1 i.2)
  rw [integral_bh_fdp_univ_eq_measureReal_simes hα₀ (fun i : ↥I₀ ↦ hP_meas i.1 i.2)] at hint
  simp only [Finset.card_univ, Fintype.card_coe] at hint
  have hI₀_ne : (#I₀ : ℝ) ≠ 0 := by exact_mod_cast hI₀.card_pos.ne'
  rw [hint]; field_simp [hI₀_ne]

theorem simes_equality_of_iIndepFun_univ {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} (I₀ : Finset ι) (hI₀ : I₀.Nonempty) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) :
    μ.real {x | ∃ k : Fin (Fintype.card ↥I₀), Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
        α * ((k : ℕ) + 1 : ℝ) / (#I₀ : ℝ)} = α :=
  simes_equality_of_iIndepFun I₀ hI₀ hα₀ hα₁ (fun i _ ↦ hP_meas i)
    (hP_indep.precomp Subtype.coe_injective) hP_unif

end SimesInequality

/-! ### Hommel's factor and Goeman's Lemma 2 (step-down Simes inequality) -/

section HommelAndStepDownSimes

variable {ι : Type*}

/-- Hommel's factor
`h(α) = sup ({0} ∪ {i ∈ Icc 1 #ι | ∀ j ∈ Icc 1 i, p_{(#ι - i + j)} > α * j / i})`. -/
noncomputable def hommelFactor [Fintype ι] (α : ℝ) (p : ι → ℝ) : ℕ := by
  classical
  exact (insert 0 ((Finset.Icc 1 (Fintype.card ι)).filter fun i ↦
    ∀ r : Fin (Fintype.card ι), Fintype.card ι - i ≤ r.1 →
      α * ((r.1 + i + 1 - Fintype.card ι : ℕ) : ℝ) / (i : ℝ) <
        Fintype.orderStatistic r p)).sup id

theorem hommelFactor_def [Fintype ι] (α : ℝ) (p : ι → ℝ) :
    hommelFactor α p = by
      classical
      exact (insert 0 ((Finset.Icc 1 (Fintype.card ι)).filter fun i ↦
        ∀ r : Fin (Fintype.card ι), Fintype.card ι - i ≤ r.1 →
          α * ((r.1 + i + 1 - Fintype.card ι : ℕ) : ℝ) / (i : ℝ) <
            Fintype.orderStatistic r p)).sup id := rfl

theorem hommelFactor_le_card [Fintype ι] (α : ℝ) (p : ι → ℝ) :
    hommelFactor α p ≤ Fintype.card ι := by
  classical
  dsimp only [hommelFactor]
  refine Finset.sup_le fun i hi ↦ ?_
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hi
  rcases hi with rfl | ⟨⟨_, him⟩, _⟩ <;> [exact Nat.zero_le _; exact him]

theorem le_hommelFactor_of_forall [Fintype ι] (α : ℝ) (p : ι → ℝ) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ Fintype.card ι)
    (hforall : ∀ j ∈ Finset.Icc 1 i, ∀ h : Fintype.card ι - i + j - 1 < Fintype.card ι,
        α * (j : ℝ) / (i : ℝ) < Fintype.orderStatistic ⟨Fintype.card ι - i + j - 1, h⟩ p) :
    i ≤ hommelFactor α p := by
  classical
  dsimp only [hommelFactor]
  refine Finset.le_sup (f := id) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, fun r hr ↦ ?_⟩))
  let j := r.1 + i + 1 - Fintype.card ι
  have hr_lt := r.isLt
  have hj_mem : j ∈ Finset.Icc 1 i :=
    Finset.mem_Icc.mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
  have hlt_m : Fintype.card ι - i + j - 1 < Fintype.card ι := by dsimp [j]; omega
  simpa only [show (⟨Fintype.card ι - i + j - 1, hlt_m⟩ : Fin (Fintype.card ι)) = r from
    Fin.ext (by dsimp [j]; omega)] using hforall j hj_mem hlt_m

theorem forall_of_le_hommelFactor [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi_le : i ≤ hommelFactor α p) :
    i ≤ Fintype.card ι ∧ ∀ j ∈ Finset.Icc 1 i,
      ∀ h : Fintype.card ι - i + j - 1 < Fintype.card ι,
        α * (j : ℝ) / (i : ℝ) < Fintype.orderStatistic ⟨Fintype.card ι - i + j - 1, h⟩ p := by
  classical
  refine ⟨hi_le.trans (hommelFactor_le_card α p), fun j hj hlt_m ↦ ?_⟩
  rw [Finset.mem_Icc] at hj
  let S := (Finset.Icc 1 (Fintype.card ι)).filter fun k ↦
    ∀ r : Fin (Fintype.card ι), Fintype.card ι - k ≤ r.1 →
      α * ((r.1 + k + 1 - Fintype.card ι : ℕ) : ℝ) / (k : ℝ) < Fintype.orderStatistic r p
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    Finset.exists_mem_eq_sup (insert 0 S) ⟨0, Finset.mem_insert_self 0 S⟩ id
  have hk_val : hommelFactor α p = k := by dsimp only [hommelFactor]; exact hk_eq
  rw [hk_val] at hi_le
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hk_mem
  rcases hk_mem with rfl | ⟨⟨_, _⟩, hk_prop⟩
  · omega
  · let r : Fin (Fintype.card ι) := ⟨Fintype.card ι - i + j - 1, hlt_m⟩
    have hr_stat := hk_prop r (by dsimp [r]; omega)
    rw [show r.1 + k + 1 - Fintype.card ι = k - i + j by dsimp [r]; omega] at hr_stat
    have hfrac : α * (j : ℝ) / (i : ℝ) ≤ α * ((k - i + j : ℕ) : ℝ) / (k : ℝ) := by
      have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi₁
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (hi₁.trans hi_le)
      rw [div_le_div_iff₀ hi_pos hk_pos]
      have hreal : (j : ℝ) * (k : ℝ) ≤ ((k - i + j : ℕ) : ℝ) * (i : ℝ) := by
        exact_mod_cast (by zify [show i ≤ k from hi_le]; nlinarith : j * k ≤ (k - i + j) * i)
      calc α * (j : ℝ) * (k : ℝ) = α * ((j : ℝ) * (k : ℝ)) := by ring
        _ ≤ α * (((k - i + j : ℕ) : ℝ) * (i : ℝ)) := mul_le_mul_of_nonneg_left hreal hα
        _ = α * ((k - i + j : ℕ) : ℝ) * (i : ℝ) := by ring
    exact hfrac.trans_lt hr_stat

theorem hommelFactor_mono_pvalues [Fintype ι] (α : ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    hommelFactor α p ≤ hommelFactor α q := by
  classical
  dsimp only [hommelFactor]
  refine Finset.sup_mono (Finset.insert_subset_insert _ fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, fun r hr ↦ (hi.2 r hr).trans_le (orderStatistic_mono_fun r hpq)⟩

theorem measurable_hommelFactor {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ hommelFactor α (fun i ↦ P i x) := by
  classical
  let h : 𝒳 → ℕ := fun x ↦ hommelFactor α (fun i ↦ P i x)
  have h_ge_meas (n : ℕ) : MeasurableSet {x | n ≤ h x} := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have h_eq : {x | n ≤ h x} = ⋃ i ∈ Finset.Icc n (Fintype.card ι),
          ⋂ r : Fin (Fintype.card ι), if Fintype.card ι - i ≤ r.1 then
            {x | α * ((r.1 + i + 1 - Fintype.card ι : ℕ) : ℝ) / (i : ℝ) <
              Fintype.orderStatistic r (fun j ↦ P j x)} else Set.univ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_Icc]
        constructor
        · intro hle
          let S := (Finset.Icc 1 (Fintype.card ι)).filter fun i ↦
            ∀ r : Fin (Fintype.card ι), Fintype.card ι - i ≤ r.1 →
              α * ((r.1 + i + 1 - Fintype.card ι : ℕ) : ℝ) / (i : ℝ) <
                Fintype.orderStatistic r (fun j ↦ P j x)
          obtain ⟨i, hi_mem, hi_eq⟩ :=
            Finset.exists_mem_eq_sup (insert 0 S) ⟨0, Finset.mem_insert_self 0 S⟩ id
          have h_eq_i : h x = i := hi_eq
          rw [h_eq_i] at hle
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hi_mem
          rcases hi_mem with rfl | ⟨⟨_, him⟩, hi_prop⟩
          · omega
          · refine ⟨i, ⟨hle, him⟩, fun r ↦ ?_⟩; split_ifs with hr <;> [exact hi_prop r hr; trivial]
        · rintro ⟨i, ⟨hni, him⟩, hi_prop⟩
          refine hni.trans (Finset.le_sup (f := id) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hn1.trans hni, him⟩, fun r hr ↦ by simpa [hr] using hi_prop r⟩)))
      rw [h_eq]
      refine Finset.measurableSet_biUnion _ fun i _ ↦ MeasurableSet.iInter fun r ↦ ?_
      split_ifs <;> [exact measurableSet_lt measurable_const (measurable_orderStatistic r hP);
        exact MeasurableSet.univ]
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : h ⁻¹' {k} = {x | k ≤ h x} \ {x | k + 1 ≤ h x} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [hpre]; exact (h_ge_meas k).diff (h_ge_meas (k + 1))

private theorem card_coe_filter_eq_filter (I₀ : Finset ι) (p : ι → ℝ) (t : ℝ) :
    #(Finset.univ.filter fun i : ↥I₀ ↦ p i.1 ≤ t) = #(I₀.filter fun i : ι ↦ p i ≤ t) := by
  classical
  refine Finset.card_bij (fun (i : ↥I₀) _ ↦ i.1)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)

/-- Subset comparison of order statistics: `#ι - #I₀ + k ≤ r` implies `p_{(k : I₀)} ≤ p_{(r)}`. -/
theorem orderStatistic_restrict_le [Fintype ι] (I₀ : Finset ι) (p : ι → ℝ)
    (k : Fin (Fintype.card ↥I₀)) (r : Fin (Fintype.card ι))
    (hkr : Fintype.card ι - #I₀ + k.1 ≤ r.1) :
    Fintype.orderStatistic k (fun i : ↥I₀ ↦ p i.1) ≤ Fintype.orderStatistic r p := by
  classical
  rw [Fintype.orderStatistic_le_iff, card_coe_filter_eq_filter]
  set t := Fintype.orderStatistic r p
  have hr_card : r.1 + 1 ≤ (Finset.univ.filter fun i : ι ↦ p i ≤ t).card :=
    Fintype.card_filter_le_orderStatistic r p
  have hsplit : (Finset.univ.filter fun i : ι ↦ p i ≤ t).card =
      (I₀.filter fun i : ι ↦ p i ≤ t).card +
        ((Finset.univ \ I₀).filter fun i : ι ↦ p i ≤ t).card := by
    rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
      ← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.subset_univ I₀)]
  have hout_le :
      ((Finset.univ \ I₀).filter fun i : ι ↦ p i ≤ t).card ≤ Fintype.card ι - #I₀ := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ]
  omega

/-- **Deterministic pigeonhole lemma for Hommel's factor (Goeman 2019, Lemma 2).**
Whenever `hommelFactor α p < #I₀` (which forces `I₀.Nonempty`), there exists
`k : Fin (Fintype.card ↥I₀)` such that `p_{(k : I₀)} ≤ α * (k + 1) / #I₀`. -/
theorem exists_orderStatistic_le_of_hommelFactor_lt [Fintype ι]
    (I₀ : Finset ι) (α : ℝ) (p : ι → ℝ) (hlt : hommelFactor α p < #I₀) :
    ∃ k : Fin (Fintype.card ↥I₀), Fintype.orderStatistic k (fun i : ↥I₀ ↦ p i.1) ≤
        α * ((k : ℕ) + 1 : ℝ) / (#I₀ : ℝ) := by
  classical
  have hI₀_pos : 1 ≤ #I₀ := by omega
  have hI₀_card : #I₀ ≤ Fintype.card ι := Finset.card_le_univ I₀
  have hnot_mem : ¬ ∀ r : Fin (Fintype.card ι), Fintype.card ι - #I₀ ≤ r.1 →
      α * ((r.1 + #I₀ + 1 - Fintype.card ι : ℕ) : ℝ) / (#I₀ : ℝ) <
        Fintype.orderStatistic r p := by
    intro hforall
    have hle : #I₀ ≤ hommelFactor α p := by
      dsimp only [hommelFactor]
      exact Finset.le_sup (f := id) (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI₀_pos, hI₀_card⟩, hforall⟩))
    omega
  push Not at hnot_mem
  obtain ⟨r, hr_ge, hr_le⟩ := hnot_mem
  have hr_lt := r.isLt
  have hk_lt : r.1 + #I₀ - Fintype.card ι < Fintype.card ↥I₀ := by rw [Fintype.card_coe]; omega
  let k : Fin (Fintype.card ↥I₀) := ⟨r.1 + #I₀ - Fintype.card ι, hk_lt⟩
  have hkr : Fintype.card ι - #I₀ + k.1 ≤ r.1 := by dsimp [k]; omega
  have hk_add : (k : ℕ) + 1 = r.1 + #I₀ + 1 - Fintype.card ι := by dsimp [k]; omega
  refine ⟨k, (orderStatistic_restrict_le I₀ p k r hkr).trans ?_⟩
  have hcast : ((k : ℕ) + 1 : ℝ) = ((r.1 + #I₀ + 1 - Fintype.card ι : ℕ) : ℝ) := by
    exact_mod_cast hk_add
  rw [hcast]; exact hr_le

/-- **Goeman's step-down Simes inequality (Goeman 2019, Lemma 2).** Under `IsPRDSOn (↑I₀) P μ`
and super-uniformity on `[0, 1]` for nonempty `I₀`, for every `α ∈ [0, 1]`,
`μ.real {x | hommelFactor α (P · x) = 0 ∨ ∃ k, p_{(k : I₀)} ≤ α * (k + 1) / h(α)} ≤ α`. -/
theorem stepDownSimes_inequality_of_isPRDSOn {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (I₀ : Finset ι) (hI₀ : I₀.Nonempty)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : IsPRDSOn (↑I₀ : Set ι) P μ)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    μ.real {x | hommelFactor α (fun i ↦ P i x) = 0 ∨ ∃ k : Fin (Fintype.card ↥I₀),
        Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
          α * ((k : ℕ) + 1 : ℝ) / (hommelFactor α (fun i ↦ P i x) : ℝ)} ≤ α := by
  have hsub : {x | hommelFactor α (fun i ↦ P i x) = 0 ∨ ∃ k : Fin (Fintype.card ↥I₀),
        Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
          α * ((k : ℕ) + 1 : ℝ) / (hommelFactor α (fun i ↦ P i x) : ℝ)} ⊆
      {x | ∃ k : Fin (Fintype.card ↥I₀), Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
          α * ((k : ℕ) + 1 : ℝ) / (#I₀ : ℝ)} := by
    intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
    by_cases hlt : hommelFactor α (fun i ↦ P i x) < #I₀
    · exact exists_orderStatistic_le_of_hommelFactor_lt I₀ α (fun i ↦ P i x) hlt
    · have hge : #I₀ ≤ hommelFactor α (fun i ↦ P i x) := le_of_not_gt hlt
      have hpos : 0 < hommelFactor α (fun i ↦ P i x) := lt_of_lt_of_le hI₀.card_pos hge
      rcases hx with h0 | ⟨k, hk⟩
      · exact absurd h0 hpos.ne'
      · exact ⟨k, hk.trans (div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast hI₀.card_pos) (by exact_mod_cast hge))⟩
  exact (measureReal_mono hsub).trans
    (simes_inequality_of_isPRDSOn I₀ hα₀ hα₁ hP_meas hP_prds hP_unif)

end HommelAndStepDownSimes

/-! ### All-Resolutions Inference (`ARI`) and simultaneous FDP confidence envelopes -/

section ARIAndConfidenceEnvelopes

variable {ι 𝒳 : Type*}

/-- Adaptive All-Resolutions Inference (`ARI`) reference set at level `α`: `Finset.univ` when
`hommelFactor α p = 0`, and `simesRefSet (α * #ι / hommelFactor α p) p (k + 1)` otherwise. -/
noncomputable def ariRefSet [Fintype ι] (α : ℝ) (p : ι → ℝ)
    (k : Fin (Fintype.card ι)) : Finset ι :=
  if hommelFactor α p = 0 then Finset.univ
  else simesRefSet (α * (Fintype.card ι : ℝ) / (hommelFactor α p : ℝ)) p (k + 1)

theorem ariRefSet_def [Fintype ι] (α : ℝ) (p : ι → ℝ) (k : Fin (Fintype.card ι)) :
    ariRefSet α p k = if hommelFactor α p = 0 then Finset.univ
      else simesRefSet (α * (Fintype.card ι : ℝ) / (hommelFactor α p : ℝ)) p (k + 1) := rfl

@[simp]
theorem ariRefSet_of_hommelFactor_eq_zero [Fintype ι] {α : ℝ} {p : ι → ℝ}
    (h0 : hommelFactor α p = 0) (k : Fin (Fintype.card ι)) :
    ariRefSet α p k = Finset.univ := by simp only [ariRefSet_def, h0, ↓reduceIte]

theorem ariRefSet_of_hommelFactor_pos [Fintype ι] {α : ℝ} {p : ι → ℝ}
    (hpos : 0 < hommelFactor α p) (k : Fin (Fintype.card ι)) :
    ariRefSet α p k =
      simesRefSet (α * (Fintype.card ι : ℝ) / (hommelFactor α p : ℝ)) p (k + 1) := by
  simp only [ariRefSet_def, hpos.ne', ↓reduceIte]

theorem isForestStructured_ariRefSet [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) : IsForestStructured (ariRefSet α p) := by
  by_cases h0 : hommelFactor α p = 0
  · rw [isForestStructured_def]; intro k₁ k₂
    rw [ariRefSet_of_hommelFactor_eq_zero h0, ariRefSet_of_hommelFactor_eq_zero h0]; simp
  · have hpos : 0 < hommelFactor α p := Nat.pos_of_ne_zero h0
    have heq : ariRefSet α p = fun k : Fin (Fintype.card ι) ↦
        simesRefSet (α * (Fintype.card ι : ℝ) / (hommelFactor α p : ℝ)) p (k + 1) :=
      funext (ariRefSet_of_hommelFactor_pos hpos)
    rw [heq]; exact isForestStructured_simesRefSet (by positivity) p

/-- Measurability of `x ↦ ariRefSet α (P · x) k` for measurable coordinates `P`. -/
theorem measurable_ariRefSet {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype ι] (α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) (k : Fin (Fintype.card ι)) :
    Measurable fun x ↦ ariRefSet α (fun i ↦ P i x) k := by
  rw [measurable_finset_iff]
  intro i
  refine measurableSet_setOfPred.mp ?_
  let h : 𝒳 → ℕ := fun x ↦ hommelFactor α (fun j ↦ P j x)
  have hh : Measurable h := measurable_hommelFactor α hP
  have h_eq : {x | i ∈ ariRefSet α (fun j ↦ P j x) k} =
      {x | h x = 0} ∪ ⋃ m ∈ Finset.Icc 1 (Fintype.card ι),
        ({x | h x = m} ∩
          {x | i ∈ simesRefSet (α * (Fintype.card ι : ℝ) / (m : ℝ))
            (fun j ↦ P j x) (k + 1)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_Icc]
    constructor
    · intro hi
      by_cases h0 : h x = 0
      · exact Or.inl h0
      · right
        have hpos : 0 < h x := Nat.pos_of_ne_zero h0
        refine ⟨h x, ⟨hpos, hommelFactor_le_card α _⟩, rfl, ?_⟩
        rwa [ariRefSet_of_hommelFactor_pos hpos] at hi
    · rintro (h0 | ⟨m, hm, hxm, him⟩)
      · rw [ariRefSet_of_hommelFactor_eq_zero h0]
        exact Finset.mem_univ i
      · have hpos : 0 < h x := hxm ▸ hm.1
        rw [ariRefSet_of_hommelFactor_pos hpos]
        dsimp only [h] at hxm
        rw [hxm]
        exact him
  rw [h_eq]
  exact (measurableSet_eq_fun hh measurable_const).union
    (Finset.measurableSet_biUnion _ fun m _ ↦
      (measurableSet_eq_fun hh measurable_const).inter
        (measurableSet_setOfPred.mpr
          (measurable_finset_iff.mp (measurable_simesRefSet _ hP (k + 1)) i)))

/-- All-Resolutions Inference (`ARI`) post-hoc false-discovery bound `ariBound α p S`. -/
noncomputable def ariBound [Fintype ι] [DecidableEq ι]
    (α : ℝ) (p : ι → ℝ) (S : Finset ι) : ℕ :=
  dbnrBound (ariRefSet α p) (fun k ↦ (k : ℕ)) S

theorem ariBound_def [Fintype ι] [DecidableEq ι] (α : ℝ) (p : ι → ℝ) (S : Finset ι) :
    ariBound α p S = dbnrBound (ariRefSet α p) (fun k ↦ (k : ℕ)) S := rfl

theorem ariBound_eq_zero_of_hommelFactor_eq_zero [Fintype ι] [DecidableEq ι]
    {α : ℝ} {p : ι → ℝ} (h0 : hommelFactor α p = 0) (S : Finset ι) :
    ariBound α p S = 0 := by
  by_cases hι : IsEmpty ι
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; rw [ariBound_def, dbnrBound_empty]
  · rw [not_isEmpty_iff] at hι
    let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    have hle := dbnrBound_le_sum_add_card_sdiff (ariRefSet α p) (fun k ↦ (k : ℕ)) S {k₀}
    have hbi : ({k₀} : Finset (Fin (Fintype.card ι))).biUnion (ariRefSet α p) = Finset.univ := by
      ext i; simp [ariRefSet_of_hommelFactor_eq_zero h0]
    have hsdiff : S \ Finset.univ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ S)
    rw [Finset.sum_singleton, hbi, hsdiff, Finset.card_empty, add_zero] at hle
    exact Nat.eq_zero_of_le_zero (by simpa [ariBound_def, k₀] using hle)

theorem ariBound_eq_simesBound_of_hommelFactor_pos [Fintype ι] [DecidableEq ι]
    {α : ℝ} {p : ι → ℝ} (hpos : 0 < hommelFactor α p) (S : Finset ι) :
    ariBound α p S = simesBound (α * (Fintype.card ι : ℝ) / (hommelFactor α p : ℝ)) p S := by
  rw [ariBound_def, simesBound_def]; congr 1; funext k
  exact ariRefSet_of_hommelFactor_pos hpos k

theorem ariBound_eq_jerBound [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) (S : Finset ι) : ariBound α p S = jerBound (ariRefSet α p) (fun k ↦ (k : ℕ)) S :=
  (jerBound_eq_dbnrBound_of_isForestStructured (isForestStructured_ariRefSet hα p) _ S).symm

/-- **Pointwise dominance of Simes by ARI:** for `0 ≤ α`, `ariBound α p S ≤ simesBound α p S`. -/
theorem ariBound_le_simesBound [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) (S : Finset ι) : ariBound α p S ≤ simesBound α p S := by
  by_cases h0 : hommelFactor α p = 0
  · rw [ariBound_eq_zero_of_hommelFactor_eq_zero h0]; exact Nat.zero_le _
  · have hpos : 0 < hommelFactor α p := Nat.pos_of_ne_zero h0
    rw [ariBound_eq_simesBound_of_hommelFactor_pos hpos]
    have hlam : α ≤ α * (Fintype.card ι : ℝ) / (hommelFactor α p : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hpos)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hommelFactor_le_card α p) hα
    exact simesBound_anti_level hlam p S

@[simp]
theorem ariBound_empty [Fintype ι] [DecidableEq ι] (α : ℝ) (p : ι → ℝ) :
    ariBound α p ∅ = 0 := by rw [ariBound_def, dbnrBound_empty]

theorem ariBound_le_card [Fintype ι] [DecidableEq ι] (α : ℝ) (p : ι → ℝ) (S : Finset ι) :
    ariBound α p S ≤ #S := by rw [ariBound_def]; exact dbnrBound_le_card _ _ S

theorem isCardBounded_ariBound [Fintype ι] [DecidableEq ι] (α : ℝ) (p : ι → ℝ) :
    IsCardBounded (ariBound α p) := ariBound_le_card α p

theorem ariBound_mono_set [Fintype ι] [DecidableEq ι] (α : ℝ) (p : ι → ℝ)
    {S T : Finset ι} (hST : S ⊆ T) : ariBound α p S ≤ ariBound α p T := by
  rw [ariBound_def, ariBound_def]; exact dbnrBound_mono _ _ hST

theorem ariBound_mono_pvalues [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : 0 ≤ α)
    {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) (S : Finset ι) :
    ariBound α p S ≤ ariBound α q S := by
  by_cases hp0 : hommelFactor α p = 0
  · rw [ariBound_eq_zero_of_hommelFactor_eq_zero hp0]; exact Nat.zero_le _
  · have hp_pos : 0 < hommelFactor α p := Nat.pos_of_ne_zero hp0
    have hq_pos : 0 < hommelFactor α q := lt_of_lt_of_le hp_pos (hommelFactor_mono_pvalues α hpq)
    rw [ariBound_eq_simesBound_of_hommelFactor_pos hp_pos,
      ariBound_eq_simesBound_of_hommelFactor_pos hq_pos]
    have hlam : α * (Fintype.card ι : ℝ) / (hommelFactor α q : ℝ) ≤
        α * (Fintype.card ι : ℝ) / (hommelFactor α p : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp_pos)
        (by exact_mod_cast hommelFactor_mono_pvalues α hpq)
    exact (simesBound_anti_level hlam p S).trans (simesBound_mono_pvalues _ hpq S)

private theorem card_simesRefSet_inter_eq [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (p : ι → ℝ) (k : ℕ) (I₀ : Finset ι) :
    #(simesRefSet lam p k ∩ I₀) =
      #(Finset.univ.filter fun i : ↥I₀ ↦ p i.1 ≤ lam * (k : ℝ) / (Fintype.card ι : ℝ)) := by
  classical
  rw [card_coe_filter_eq_filter, Finset.inter_comm]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_inter, mem_simesRefSet_iff]

/-- Joint error rate (`JER`) control of the Simes reference family under `IsPRDSOn`. -/
theorem hasControlledJER_simesRefSet_of_isPRDSOn [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hPRDS : ∀ μ ∈ ℱ, IsPRDSOn (↑(trueNulls H μ) : Set ι) P μ)
    (hunif : ∀ μ ∈ ℱ, ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    HasControlledJER H ℱ α (fun x (k : Fin (Fintype.card ι)) ↦ simesRefSet α (fun i ↦ P i x) (k +
      1))
      (fun _ (k : Fin (Fintype.card ι)) ↦ (k : ℕ)) := by
  intro μ hμ; have : IsProbabilityMeasure μ := hprob μ hμ
  let I₀ := trueNulls H μ
  have hsub : {x | ∃ k : Fin (Fintype.card ι),
        (k : ℕ) < falseDiscoveries H μ (simesRefSet α (fun i ↦ P i x) (k + 1))} ⊆
      {x | ∃ k : Fin (Fintype.card ↥I₀), Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
          α * ((k : ℕ) + 1 : ℝ) / (#I₀ : ℝ)} := by
    rintro x ⟨k, hk⟩
    rw [falseDiscoveries_def, card_simesRefSet_inter_eq] at hk
    have hk_lt : (k : ℕ) < Fintype.card ↥I₀ := hk.trans_le (Finset.card_le_univ _)
    let k' : Fin (Fintype.card ↥I₀) := ⟨k.1, hk_lt⟩
    have hstat := (Fintype.orderStatistic_le_iff k' (fun i : ↥I₀ ↦ P i.1 x) _).mpr
      (by simpa [k'] using hk)
    have hI₀_pos : 0 < #I₀ := by rw [← Fintype.card_coe]; exact Nat.zero_lt_of_lt hk_lt
    exact ⟨k', hstat.trans (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hI₀_pos) (by exact_mod_cast Finset.card_le_univ I₀))⟩
  exact (measureReal_mono hsub).trans
    (simes_inequality_of_isPRDSOn I₀ hα₀ hα₁ hP_meas (hPRDS μ hμ) (hunif μ hμ))

/-- **Simultaneous `FDP` confidence envelope validity for Simes's bound.** -/
theorem isConfidenceEnvelope_simesBound_of_isPRDSOn [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hPRDS : ∀ μ ∈ ℱ, IsPRDSOn (↑(trueNulls H μ) : Set ι) P μ)
    (hunif : ∀ μ ∈ ℱ, ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ simesBound α (fun i ↦ P i x)) := by
  rw [show (fun x ↦ simesBound α (fun i ↦ P i x)) = fun x ↦ dbnrBound
      (fun k : Fin (Fintype.card ι) ↦ simesRefSet α (fun i ↦ P i x) (k + 1)) (fun k ↦ (k : ℕ))
    from funext fun x ↦ funext fun S ↦ simesBound_def α (fun i ↦ P i x) S]
  exact (hasControlledJER_simesRefSet_of_isPRDSOn H ℱ hα₀ hα₁ hP_meas hprob hPRDS
    hunif).isConfidenceEnvelope_dbnrBound_of_measurable hprob
    (fun k ↦ measurable_simesRefSet α hP_meas (k + 1)) (fun _ ↦ measurable_const)

/-- Joint error rate (`JER`) control of `ariRefSet α (P · x)` under `IsPRDSOn` (Goeman 2019). -/
theorem hasControlledJER_ariRefSet_of_isPRDSOn [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hPRDS : ∀ μ ∈ ℱ, IsPRDSOn (↑(trueNulls H μ) : Set ι) P μ)
    (hunif : ∀ μ ∈ ℱ, ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    HasControlledJER H ℱ α (fun x (k : Fin (Fintype.card ι)) ↦ ariRefSet α (fun i ↦ P i x) k)
      (fun _ (k : Fin (Fintype.card ι)) ↦ (k : ℕ)) := by
  intro μ hμ; have : IsProbabilityMeasure μ := hprob μ hμ
  let I₀ := trueNulls H μ
  by_cases hI₀ : I₀.Nonempty
  · have hsub : {x | ∃ k : Fin (Fintype.card ι),
          (k : ℕ) < falseDiscoveries H μ (ariRefSet α (fun i ↦ P i x) k)} ⊆
        {x | hommelFactor α (fun i ↦ P i x) = 0 ∨ ∃ k : Fin (Fintype.card ↥I₀),
          Fintype.orderStatistic k (fun i : ↥I₀ ↦ P i.1 x) ≤
            α * ((k : ℕ) + 1 : ℝ) / (hommelFactor α (fun i ↦ P i x) : ℝ)} := by
      rintro x ⟨k, hk⟩; simp only [Set.mem_ofPred_eq]
      by_cases h0 : hommelFactor α (fun i ↦ P i x) = 0
      · exact Or.inl h0
      · right
        have hpos : 0 < hommelFactor α (fun i ↦ P i x) := Nat.pos_of_ne_zero h0
        rw [ariRefSet_of_hommelFactor_pos hpos, falseDiscoveries_def, card_simesRefSet_inter_eq]
          at hk
        have hk_lt : (k : ℕ) < Fintype.card ↥I₀ := hk.trans_le (Finset.card_le_univ _)
        let k' : Fin (Fintype.card ↥I₀) := ⟨k.1, hk_lt⟩
        have hstat := (Fintype.orderStatistic_le_iff k' (fun i : ↥I₀ ↦ P i.1 x) _).mpr
          (by simpa [k'] using hk)
        have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
          by exact_mod_cast lt_of_lt_of_le hI₀.card_pos (Finset.card_le_univ I₀)
        have hcancel : (α * (Fintype.card ι : ℝ) / (hommelFactor α (fun i ↦ P i x) : ℝ)) *
              ((k' : ℕ) + 1 : ℝ) / (Fintype.card ι : ℝ) =
            α * ((k' : ℕ) + 1 : ℝ) / (hommelFactor α (fun i ↦ P i x) : ℝ) := by
          field_simp [hm_pos.ne']
        rw [hcancel] at hstat; exact ⟨k', hstat⟩
    exact (measureReal_mono hsub).trans
      (stepDownSimes_inequality_of_isPRDSOn I₀ hI₀ hα₀ hα₁ hP_meas (hPRDS μ hμ) (hunif μ hμ))
  · rw [Finset.not_nonempty_iff_eq_empty] at hI₀
    have hemp : {x | ∃ k : Fin (Fintype.card ι),
        (k : ℕ) < falseDiscoveries H μ (ariRefSet α (fun i ↦ P i x) k)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro k
      have hfd0 : falseDiscoveries H μ (ariRefSet α (fun i ↦ P i x) k) = 0 := by
        rw [falseDiscoveries_def]
        dsimp only [I₀] at hI₀
        rw [hI₀, Finset.inter_empty, Finset.card_empty]
      omega
    rw [hemp, measureReal_empty]; exact hα₀

/-- **Simultaneous `FDP` confidence envelope validity for All-Resolutions Inference (`ARI`).** -/
theorem isConfidenceEnvelope_ariBound_of_isPRDSOn [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳)) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hPRDS : ∀ μ ∈ ℱ, IsPRDSOn (↑(trueNulls H μ) : Set ι) P μ)
    (hunif : ∀ μ ∈ ℱ, ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ ariBound α (fun i ↦ P i x)) := by
  rw [show (fun x ↦ ariBound α (fun i ↦ P i x)) = fun x ↦ dbnrBound
      (fun k : Fin (Fintype.card ι) ↦ ariRefSet α (fun i ↦ P i x) k) (fun k ↦ (k : ℕ))
    from funext fun x ↦ funext fun S ↦ ariBound_def α (fun i ↦ P i x) S]
  exact (hasControlledJER_ariRefSet_of_isPRDSOn H ℱ hα₀ hα₁ hP_meas hprob hPRDS
    hunif).isConfidenceEnvelope_dbnrBound_of_measurable hprob
    (fun k ↦ measurable_ariRefSet α hP_meas k) (fun _ ↦ measurable_const)

theorem isSimultaneousConfidenceBound_simesBound_of_isPRDSOn [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳))
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hPRDS : ∀ μ ∈ ℱ, IsPRDSOn (↑(trueNulls H μ) : Set ι) P μ)
    (hunif : ∀ μ ∈ ℱ, ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    IsSimultaneousConfidenceBound H ℱ (fun x α ↦ simesBound α (fun i ↦ P i x)) :=
  fun _ hα ↦ isConfidenceEnvelope_simesBound_of_isPRDSOn H ℱ hα.1.le hα.2.le hP_meas hprob
    hPRDS hunif

theorem isSimultaneousConfidenceBound_ariBound_of_isPRDSOn [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) (ℱ : Set (Measure 𝒳))
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ)
    (hPRDS : ∀ μ ∈ ℱ, IsPRDSOn (↑(trueNulls H μ) : Set ι) P μ)
    (hunif : ∀ μ ∈ ℱ, ∀ i ∈ trueNulls H μ,
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    IsSimultaneousConfidenceBound H ℱ (fun x α ↦ ariBound α (fun i ↦ P i x)) :=
  fun _ hα ↦ isConfidenceEnvelope_ariBound_of_isPRDSOn H ℱ hα.1.le hα.2.le hP_meas hprob
    hPRDS hunif

/-- Mutual independence `iIndepFun P μ` of measurable coordinates implies `IsPRDSOn Set.univ P μ`.
-/
theorem isPRDSOn_of_iIndepFun {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ) :
    IsPRDSOn (Set.univ : Set ι) P μ := by
  classical
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  rw [isPRDSOn_iff]; intro i _
  let W : 𝒳 → ({j : ι // j ≠ i} → ℝ) := fun x j ↦ P j.1 x
  have hW_meas : Measurable W := Measurable.of_eval fun j ↦ hP_meas j.1
  have hind : IndepFun (P i) W μ :=
    (hP_indep.indepFun_set {i} {j | j ≠ i}
      (Set.disjoint_singleton_left.mpr fun h ↦ h rfl) hP_meas).comp
      (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set ι)))
      (Measurable.of_eval fun j : {j : ι // j ≠ i} ↦
        measurable_pi_apply (⟨j.1, j.2⟩ : ↥({j : ι | j ≠ i})))
  let Φ : ℝ × ({j : ι // j ≠ i} → ℝ) → (ι → ℝ) := fun uw j ↦
    if h : j = i then uw.1 else uw.2 ⟨j, h⟩
  have hΦ_meas : Measurable Φ := by
    refine Measurable.of_eval fun j ↦ ?_; dsimp only [Φ]
    split_ifs <;> [exact measurable_fst; exact (measurable_pi_apply _).comp measurable_snd]
  have hP_eq : (fun x j ↦ P j x) =ᵐ[μ] (fun x ↦ Φ (P i x, W x)) :=
    ae_of_all μ fun x ↦ funext fun j ↦ by
      dsimp only [Φ, W]; split_ifs with hji <;> [subst hji; rfl]; rfl
  have hΦ_mono : ∀ w, MonotoneOn (fun u ↦ Φ (u, w)) (Set.Icc 0 1) := fun w u₁ _ u₂ _ hu j ↦ by
    dsimp only [Φ]; split_ifs <;> [exact hu; exact le_rfl]
  exact (isPRDSOn_iff _ _ _).mp
    (IsPRDSOn.of_indepFun_monotone i hP_meas hW_meas hind hΦ_meas hP_eq hΦ_mono) i rfl

end ARIAndConfidenceEnvelopes

/-! ### Non-vacuity and strict separation witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 2` with independent uniform `[0, 1]`
`p`-values (`bhUniformWitnessMeasure`): verifies exact Simes equality `= 1 / 2` on `Finset.univ`,
`IsPRDSOn`, and `IsConfidenceEnvelope` validity at `α = 1 / 2` for `simesBound` and `ariBound`. -/
theorem simesHommelUniformWitness :
    let μ := bhUniformWitnessMeasure
    let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    let H : Fin 2 → Set (Measure (Fin 2 → ℝ)) := fun i ↦ if i = 0 then {μ} else ∅
    Nontrivial (Fin 2) ∧ iIndepFun P μ ∧ IsPRDSOn (↑(Finset.univ : Finset (Fin 2))) P μ ∧
      μ.real {x | ∃ k : Fin (Fintype.card ↥(Finset.univ : Finset (Fin 2))),
        Fintype.orderStatistic k (fun i : ↥(Finset.univ : Finset (Fin 2)) ↦ P i.1 x) ≤
          (1 / 2 : ℝ) * ((k : ℕ) + 1 : ℝ) / (#(Finset.univ : Finset (Fin 2)) : ℝ)} = 1 / 2 ∧
      IsConfidenceEnvelope H {μ} (1 / 2) (fun x ↦ simesBound (1 / 2) (fun i ↦ P i x)) ∧
      IsConfidenceEnvelope H {μ} (1 / 2) (fun x ↦ ariBound (1 / 2) (fun i ↦ P i x)) := by
  intro μ P H
  have hmeas : ∀ i : Fin 2, Measurable (P i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun P μ := bhUniformWitness_iIndepFun
  have hprds : IsPRDSOn (↑(Finset.univ : Finset (Fin 2))) P μ := by
    simpa using isPRDSOn_of_iIndepFun hmeas hind
  have hunif : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u :=
    fun i _ _ hu ↦ bhUniformWitness_marginal i hu
  have heq : μ.real {x | ∃ k : Fin (Fintype.card ↥(Finset.univ : Finset (Fin 2))),
        Fintype.orderStatistic k (fun i : ↥(Finset.univ : Finset (Fin 2)) ↦ P i.1 x) ≤
          (1 / 2 : ℝ) * ((k : ℕ) + 1 : ℝ) / (#(Finset.univ : Finset (Fin 2)) : ℝ)} = 1 / 2 :=
    simes_equality_of_iIndepFun_univ (Finset.univ : Finset (Fin 2))
      Finset.univ_nonempty (by norm_num) (by norm_num) hmeas hind hunif
  have hprob : ∀ ν ∈ ({μ} : Set (Measure (Fin 2 → ℝ))), IsProbabilityMeasure ν := by
    intro ν hν; rw [Set.mem_singleton_iff] at hν; subst hν; infer_instance
  have hprds_null : ∀ ν ∈ ({μ} : Set (Measure (Fin 2 → ℝ))),
      IsPRDSOn (↑(trueNulls H ν) : Set (Fin 2)) P ν := by
    intro ν hν; rw [Set.mem_singleton_iff] at hν; subst hν
    exact hprds.mono (Finset.coe_subset.mpr (Finset.subset_univ _))
  have hunif_null : ∀ ν ∈ ({μ} : Set (Measure (Fin 2 → ℝ))),
      ∀ i ∈ trueNulls H ν, ∀ u ∈ Set.Icc (0 : ℝ) 1, ν.real {x | P i x ≤ u} ≤ u := by
    intro ν hν i _ u hu; rw [Set.mem_singleton_iff] at hν; subst hν
    exact (hunif i (Finset.mem_univ i) u hu).le
  exact ⟨inferInstance, hind, hprds, heq,
    isConfidenceEnvelope_simesBound_of_isPRDSOn H {μ} (by norm_num) (by norm_num)
      hmeas hprob hprds_null hunif_null,
    isConfidenceEnvelope_ariBound_of_isPRDSOn H {μ} (by norm_num) (by norm_num)
      hmeas hprob hprds_null hunif_null⟩

/-- Deterministic separation witness on `Fin 3` (`p = ![1 / 10, 1 / 5, 4 / 5]`, `α = 1 / 2`)
exhibiting `hommelFactor (1 / 2) p = 1` and
`ariBound (1 / 2) p Finset.univ = 1 < 2 = simesBound (1 / 2) p Finset.univ`. -/
theorem ariBound_strictly_lt_simesBound_witness :
    let p : Fin 3 → ℝ := ![1 / 10, 1 / 5, 4 / 5]
    hommelFactor (1 / 2) p = 1 ∧ ariBound (1 / 2) p Finset.univ = 1 ∧
      simesBound (1 / 2) p Finset.univ = 2 ∧
      ariBound (1 / 2) p Finset.univ < simesBound (1 / 2) p Finset.univ := by
  intro p
  have hstat1 :
      Fintype.orderStatistic (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3))) p = 1 / 5 := by
    rw [Fintype.orderStatistic_eq_iff]; constructor
    · rw [show (Finset.univ.filter fun i : Fin 3 ↦ p i ≤ 1 / 5) = {0, 1} by
        ext i; fin_cases i <;> simp [p] <;> norm_num]; decide
    · rw [show (Finset.univ.filter fun i : Fin 3 ↦ p i < 1 / 5) = {0} by
        ext i; fin_cases i <;> simp [p] <;> norm_num]; decide
  have hstat2 :
      Fintype.orderStatistic (⟨2, by decide⟩ : Fin (Fintype.card (Fin 3))) p = 4 / 5 := by
    rw [Fintype.orderStatistic_eq_iff]; constructor
    · rw [show (Finset.univ.filter fun i : Fin 3 ↦ p i ≤ 4 / 5) = Finset.univ by
        ext i; fin_cases i <;> simp [p] <;> norm_num]; decide
    · rw [show (Finset.univ.filter fun i : Fin 3 ↦ p i < 4 / 5) = {0, 1} by
        ext i; fin_cases i <;> simp [p] <;> norm_num]; decide
  have hhommel_ge : 1 ≤ hommelFactor (1 / 2) p := by
    refine le_hommelFactor_of_forall (1 / 2) p le_rfl (by decide) fun j hj hlt ↦ ?_
    rw [Finset.mem_Icc] at hj; obtain rfl : j = 1 := by omega
    rw [show (⟨Fintype.card (Fin 3) - 1 + 1 - 1, hlt⟩ : Fin (Fintype.card (Fin 3))) =
      ⟨2, by decide⟩ from Fin.ext (by simp), hstat2]; norm_num
  have hhommel_le : hommelFactor (1 / 2) p ≤ 1 := by
    by_contra hgt
    have hprop := (forall_of_le_hommelFactor (by norm_num : (0 : ℝ) ≤ 1 / 2) p
      (by decide : 1 ≤ 2) (by omega)).2 1 (by decide) (by decide)
    rw [show (⟨Fintype.card (Fin 3) - 2 + 1 - 1, by decide⟩ : Fin (Fintype.card (Fin 3))) =
      ⟨1, by decide⟩ from Fin.ext (by simp), hstat1] at hprop; norm_num at hprop
  have hhommel : hommelFactor (1 / 2) p = 1 := le_antisymm hhommel_le hhommel_ge
  have hari_le : ariBound (1 / 2) p Finset.univ ≤ 1 := by
    rw [ariBound_eq_simesBound_of_hommelFactor_pos (by omega), hhommel]
    have hle := simesBound_le_add ((1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ) / ((1 : ℕ) : ℝ)) p
      Finset.univ (by decide : 1 ≤ 2) (by decide)
    rw [show simesRefSet ((1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ) / ((1 : ℕ) : ℝ)) p 2 =
      Finset.univ by ext i; fin_cases i <;> simp [p] <;> norm_num,
      Finset.sdiff_self, Finset.card_empty] at hle
    exact hle
  have hari_ge : 1 ≤ ariBound (1 / 2) p Finset.univ := by
    rw [ariBound_eq_simesBound_of_hommelFactor_pos (by omega), hhommel,
      simesBound_eq_inf' (by norm_num)]
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    rw [Finset.mem_Icc, Fintype.card_fin] at hk
    by_cases hk1 : k = 1
    · subst hk1
      have hmem2 : (2 : Fin 3) ∈ Finset.univ \
          simesRefSet ((1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ) / ((1 : ℕ) : ℝ)) p 1 := by
        simp [p]; norm_num
      have hpos := Finset.one_le_card.mpr ⟨2, hmem2⟩
      omega
    · omega
  have hari : ariBound (1 / 2) p Finset.univ = 1 := le_antisymm hari_le hari_ge
  have hsimes_le : simesBound (1 / 2) p Finset.univ ≤ 2 := by
    have hle := simesBound_le_add (1 / 2) p Finset.univ le_rfl (by decide)
    rw [show simesRefSet (1 / 2) p 1 = {0} by ext i; fin_cases i <;> simp [p] <;> norm_num] at hle
    exact hle.trans_eq (by decide)
  have hsimes_ge : 2 ≤ simesBound (1 / 2) p Finset.univ := by
    rw [simesBound_eq_inf' (by norm_num)]
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    rw [Finset.mem_Icc, Fintype.card_fin] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hk1
    · rw [show simesRefSet (1 / 2) p 1 = {0} by ext i; fin_cases i <;> simp [p] <;> norm_num]
      decide
    · by_cases hk2 : k = 2
      · subst hk2
        have hmem2 : (2 : Fin 3) ∈ Finset.univ \ simesRefSet (1 / 2) p 2 := by
          simp [p]; norm_num
        have hpos := Finset.one_le_card.mpr ⟨2, hmem2⟩
        omega
      · omega
  have hsimes : simesBound (1 / 2) p Finset.univ = 2 := le_antisymm hsimes_le hsimes_ge
  exact ⟨hhommel, hari, hsimes, by rw [hari, hsimes]; decide⟩

end Witnesses

end Statistics
