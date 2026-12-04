module

public import PaperLib.Statistics.Survival.LTRC.IPCWConsistency

import PaperLib.Statistics.Asymptotic.UStatisticMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Pi

/-!
# Bivariate Bilinear Second-Moment and Uniform Fourth-Moment $U$-Statistic Concentration

Finite-sample and asymptotic concentration bounds for plug-in bivariate $U$- and $V$-statistics
under i.i.d. product laws `P^{⊗ n}`:

- `ProbabilityTheory.abs_empVStat_sub_orderedUStatistic_le`: deterministic $O(n^{-1})$ reduction
  from $d$-fold empirical $V$-statistics around coordinate `k` to punctured `orderedUStatistic`.
- `ProbabilityTheory.integral_sq_sqrt_mul_avg_orderedUStatistic_bivariate_le`,
  `ProbabilityTheory.tendsto_measureReal_abs_avg_orderedUStatistic_bivariate_ge`: $O(n^{-1})$
  mean-square bound and convergence in probability to `0` for $\sqrt{n}$-scaled sample averages of
  doubly centered bivariate $U$-statistics.
- `ProbabilityTheory.tendsto_measureReal_exists_abs_empVStat_sub_ge`: uniform fourth-moment
  concentration across all sample coordinates `k : Fin n` for $d$-fold empirical $V$-statistics.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bivariate Bilinear and Uniform Fourth-Moment U-Statistic Concentration -/

section UStatisticConcentration

private lemma one_sub_prod_one_sub_le_sum :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ 1) →
      1 - ∏ j ∈ Finset.range d, (1 - a j) ≤ ∑ j ∈ Finset.range d, a j
  | 0, _, _ => by simp
  | d + 1, a, ha => by
    have ih := one_sub_prod_one_sub_le_sum d a ha
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range d, (1 - a j) :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (ha j).2
    have ha0 : 0 ≤ a d := (ha d).1
    have hprod_le : (∏ j ∈ Finset.range d, (1 - a j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (ha j).2) fun j _ ↦ by linarith [(ha j).1]
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    nlinarith

/-- Deterministic $O(n^{-1})$ approximation of the $d$-fold empirical $V$-statistic around
coordinate `k` by the punctured `orderedUStatistic` on `{i : Fin n // i ≠ k}`. -/
theorem abs_empVStat_sub_orderedUStatistic_le {Ω : Type*} {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d + 1 ≤ n) (g : Ω → (Fin d → Ω) → ℝ) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_bd : ∀ ω y, |g ω y| ≤ Cg) (k : Fin n) (z : Fin n → Ω) :
    |(n : ℝ)⁻¹ ^ d * ∑ f : Fin d → Fin n, g (z k) (z ∘ f) -
        orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i)| ≤
      2 * (d + 1 : ℝ) ^ 2 * Cg / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let N : ℕ := Fintype.card (Fin d ↪ {i : Fin n // i ≠ k})
  have hN_eq : N = (n - 1).descFactorial d := by
    simp only [N, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_unique]
  have hN_pos : 0 < N := hN_eq ▸ Nat.descFactorial_pos.mpr (by omega)
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let ι : (Fin d ↪ {i : Fin n // i ≠ k}) → (Fin d → Fin n) := fun e i ↦ (e i).1
  have hι_inj : Function.Injective ι := fun e₁ e₂ hEq ↦
    DFunLike.ext _ _ fun i ↦ Subtype.ext (congrFun hEq i)
  let G : Finset (Fin d → Fin n) := Finset.univ.image ι
  have hG_card : G.card = N := Finset.card_image_of_injective Finset.univ hι_inj
  have hN_le : N ≤ n ^ d := by
    rw [← hG_card]
    exact (Finset.card_le_univ G).trans_eq (by simp)
  let A : ℝ := ∑ f ∈ G, g (z k) (z ∘ f)
  let B : ℝ := ∑ f ∈ Finset.univ \ G, g (z k) (z ∘ f)
  have hsum_eq : (∑ f : Fin d → Fin n, g (z k) (z ∘ f)) = A + B := by
    dsimp only [A, B]
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ G)]
  have hU_eq : orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i) =
      (N : ℝ)⁻¹ * A := by
    rw [orderedUStatistic_def, smul_eq_mul]
    congr 1
    dsimp only [A, G]
    have hsum_img : (∑ f ∈ Finset.univ.image ι, g (z k) (z ∘ f)) =
        ∑ e : Fin d ↪ {i : Fin n // i ≠ k}, g (z k) (z ∘ ι e) :=
      Finset.sum_image fun _ _ _ _ hEq ↦ hι_inj hEq
    exact hsum_img.symm
  have hA_bd : |A| ≤ (N : ℝ) * Cg := by
    dsimp only [A]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun f _ ↦ hg_bd (z k) (z ∘ f)).trans_eq
      (by rw [Finset.sum_const, hG_card, nsmul_eq_mul])
  have hB_bd : |B| ≤ ((n ^ d - N : ℕ) : ℝ) * Cg := by
    dsimp only [B]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun f _ ↦ hg_bd (z k) (z ∘ f)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hG_card, nsmul_eq_mul]
  have hsplit : (n : ℝ)⁻¹ ^ d * (A + B) - (N : ℝ)⁻¹ * A =
      (n : ℝ)⁻¹ ^ d * B + ((n : ℝ)⁻¹ ^ d - (N : ℝ)⁻¹) * A := by ring
  have hN_leR : (N : ℝ) ≤ (n : ℝ) ^ d := by exact_mod_cast hN_le
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
  have h1 : |(n : ℝ)⁻¹ ^ d * B| ≤ (1 - (N : ℝ) / (n : ℝ) ^ d) * Cg := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (n : ℝ)⁻¹ ^ d * |B|
        ≤ (n : ℝ)⁻¹ ^ d * (((n ^ d - N : ℕ) : ℝ) * Cg) :=
          mul_le_mul_of_nonneg_left hB_bd (by positivity)
      _ = (n : ℝ)⁻¹ ^ d * (((n : ℝ) ^ d - (N : ℝ)) * Cg) := by
          rw [Nat.cast_sub hN_le, Nat.cast_pow]
      _ = (1 - (N : ℝ) / (n : ℝ) ^ d) * Cg := by
          rw [inv_pow]
          field_simp [hnd_pos.ne']
  have h2 : |((n : ℝ)⁻¹ ^ d - (N : ℝ)⁻¹) * A| ≤ (1 - (N : ℝ) / (n : ℝ) ^ d) * Cg := by
    have hinv_le : (n : ℝ)⁻¹ ^ d ≤ (N : ℝ)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ hN_posR hN_leR
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hinv_le), neg_sub]
    calc ((N : ℝ)⁻¹ - (n : ℝ)⁻¹ ^ d) * |A|
        ≤ ((N : ℝ)⁻¹ - (n : ℝ)⁻¹ ^ d) * ((N : ℝ) * Cg) :=
          mul_le_mul_of_nonneg_left hA_bd (sub_nonneg.mpr hinv_le)
      _ = (1 - (N : ℝ) / (n : ℝ) ^ d) * Cg := by
          rw [inv_pow]
          field_simp [hN_posR.ne', hnd_pos.ne']
  have hratio : 1 - (N : ℝ) / (n : ℝ) ^ d ≤ (d + 1 : ℝ) ^ 2 / (n : ℝ) := by
    have hN_prod : (N : ℝ) = ∏ j ∈ Finset.range d, ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
      rw [hN_eq, Nat.descFactorial_eq_prod_range]
      push_cast
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      have hle1 : 1 ≤ n := by omega
      have hle2 : j ≤ n - 1 := by omega
      rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_one]
      ring
    have hnd_prod : (n : ℝ) ^ d = ∏ _ ∈ Finset.range d, (n : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    have hdiv_eq : (N : ℝ) / (n : ℝ) ^ d =
        ∏ j ∈ Finset.range d, (1 - ((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [hN_prod, hnd_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      field_simp [hn_pos.ne']
    have ha_bd : ∀ j : ℕ, 0 ≤ ((min j d + 1 : ℕ) : ℝ) / (n : ℝ) ∧
        ((min j d + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := fun j ↦ by
      refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
      exact_mod_cast (by omega : min j d + 1 ≤ n)
    have hprod_min :
        (∏ j ∈ Finset.range d, (1 - ((j + 1 : ℕ) : ℝ) / (n : ℝ))) =
        ∏ j ∈ Finset.range d, (1 - ((min j d + 1 : ℕ) : ℝ) / (n : ℝ)) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [min_eq_left (Finset.mem_range.mp hj).le]
    have hsum_le : (∑ j ∈ Finset.range d, ((min j d + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        (d + 1 : ℝ) ^ 2 / (n : ℝ) := by
      have hterm : ∀ j ∈ Finset.range d,
          ((min j d + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (d + 1 : ℝ) / (n : ℝ) := fun j _ ↦ by
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : min j d + 1 ≤ d + 1)) hn_pos.le
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hd1 : (d : ℝ) ≤ d + 1 := by linarith
      calc (d : ℝ) * ((d + 1 : ℝ) / (n : ℝ))
          = (d : ℝ) * (d + 1 : ℝ) / (n : ℝ) := by ring
        _ ≤ (d + 1 : ℝ) * (d + 1 : ℝ) / (n : ℝ) := by gcongr
        _ = (d + 1 : ℝ) ^ 2 / (n : ℝ) := by ring
    rw [hdiv_eq, hprod_min]
    exact (one_sub_prod_one_sub_le_sum d _ ha_bd).trans hsum_le
  rw [hsum_eq, hU_eq, hsplit]
  refine (abs_add_le _ _).trans ?_
  calc |(n : ℝ)⁻¹ ^ d * B| + |((n : ℝ)⁻¹ ^ d - (N : ℝ)⁻¹) * A|
      ≤ (1 - (N : ℝ) / (n : ℝ) ^ d) * Cg + (1 - (N : ℝ) / (n : ℝ) ^ d) * Cg :=
        add_le_add h1 h2
    _ = 2 * (1 - (N : ℝ) / (n : ℝ) ^ d) * Cg := by ring
    _ ≤ 2 * ((d + 1 : ℝ) ^ 2 / (n : ℝ)) * Cg :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio zero_le_two) hCg
    _ = 2 * (d + 1 : ℝ) ^ 2 * Cg / (n : ℝ) := by ring

private lemma integral_bivariate_prod_eq_zero_of_singleton_first {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r n : ℕ}
    {Φ : Ω → (Fin (r + 1) → Ω) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    {CΦ : ℝ} (hΦ_bd : ∀ ω y, |Φ ω y| ≤ CΦ)
    (hmean1 : ∀ y : Fin (r + 1) → Ω, ∫ ω, Φ ω y ∂P = 0)
    (k₁ k₂ : Fin n) (e₁ e₂ : Fin (r + 1) ↪ Fin n)
    (hk₁ : k₁ ∉ insert k₂ (Finset.univ.image e₁ ∪ Finset.univ.image e₂)) :
    ∫ z : Fin n → Ω, Φ (z k₁) (z ∘ e₁) * Φ (z k₂) (z ∘ e₂)
      ∂(Measure.pi fun _ : Fin n ↦ P) = 0 := by
  have hk1_ne_k2 : k₁ ≠ k₂ := fun h ↦ hk₁ (h ▸ Finset.mem_insert_self k₁ _)
  have hk1_e1 : ∀ i : Fin (r + 1), e₁ i ≠ k₁ := fun i h ↦
    hk₁ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)))
  have hk1_e2 : ∀ i : Fin (r + 1), e₂ i ≠ k₁ := fun i h ↦
    hk₁ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)))
  let sp := Equiv.piSplitAt k₁ (fun _ : Fin n ↦ Ω)
  have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ P) k₁
  let k₂' : {i : Fin n // i ≠ k₁} := ⟨k₂, hk1_ne_k2.symm⟩
  let e₁' : Fin (r + 1) → {i : Fin n // i ≠ k₁} := fun i ↦ ⟨e₁ i, hk1_e1 i⟩
  let e₂' : Fin (r + 1) → {i : Fin n // i ≠ k₁} := fun i ↦ ⟨e₂ i, hk1_e2 i⟩
  let F : Ω × ({i : Fin n // i ≠ k₁} → Ω) → ℝ :=
    fun p ↦ Φ p.1 (p.2 ∘ e₁') * Φ (p.2 k₂') (p.2 ∘ e₂')
  have hF_meas : Measurable F := by
    have m1 : Measurable (fun p : Ω × ({i : Fin n // i ≠ k₁} → Ω) ↦ Φ p.1 (p.2 ∘ e₁')) :=
      hΦ_meas.comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e₁' i)).comp measurable_snd))
    have m2 : Measurable (fun p : Ω × ({i : Fin n // i ≠ k₁} → Ω) ↦
        Φ (p.2 k₂') (p.2 ∘ e₂')) :=
      hΦ_meas.comp (((measurable_pi_apply k₂').comp measurable_snd).prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e₂' i)).comp measurable_snd))
    exact m1.mul m2
  have hF_bd : ∀ p, |F p| ≤ CΦ ^ 2 := fun p ↦ by
    dsimp only [F]; rw [abs_mul, sq]
    exact mul_le_mul (hΦ_bd _ _) (hΦ_bd _ _) (abs_nonneg _)
      ((abs_nonneg (Φ p.1 (p.2 ∘ e₁'))).trans (hΦ_bd _ _))
  have hF_int : Integrable F (P.prod (Measure.pi fun _ : {i : Fin n // i ≠ k₁} ↦ P)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (CΦ ^ 2) (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hF_bd p)
  have hpt : (fun z : Fin n → Ω ↦ Φ (z k₁) (z ∘ e₁) * Φ (z k₂) (z ∘ e₂)) = F ∘ sp := by
    ext z
    have hzk1 : (sp z).1 = z k₁ := by simp [sp, Equiv.piSplitAt]
    have hzk2 : (sp z).2 k₂' = z k₂ := by simp [sp, k₂', Equiv.piSplitAt]
    have hze1 : (sp z).2 ∘ e₁' = z ∘ e₁ := by ext i; simp [sp, e₁', Equiv.piSplitAt]
    have hze2 : (sp z).2 ∘ e₂' = z ∘ e₂ := by ext i; simp [sp, e₂', Equiv.piSplitAt]
    dsimp only [F, Function.comp_apply]
    rw [hzk1, hzk2, hze1, hze2]
  rw [hpt, show (∫ z : Fin n → Ω, (F ∘ sp) z ∂(Measure.pi fun _ : Fin n ↦ P)) =
      ∫ p : Ω × ({i : Fin n // i ≠ k₁} → Ω), F p
        ∂(P.prod (Measure.pi fun _ : {i : Fin n // i ≠ k₁} ↦ P)) from by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable]
    rfl, integral_prod_symm F hF_int]
  refine integral_eq_zero_of_ae (.of_forall fun z' ↦ ?_)
  dsimp only [F]
  rw [integral_mul_const, hmean1 (z' ∘ e₁'), zero_mul]
  rfl

private lemma integral_bivariate_prod_eq_zero_of_diag_disjoint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r n : ℕ}
    {Φ : Ω → (Fin (r + 1) → Ω) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    {CΦ : ℝ} (hΦ_bd : ∀ ω y, |Φ ω y| ≤ CΦ)
    (hmean2 : ∀ ω : Ω, ∫ y : Fin (r + 1) → Ω, Φ ω y ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) = 0)
    (k : Fin n) (e₁ e₂ : Fin (r + 1) ↪ Fin n)
    (hk : k ∉ Finset.univ.image e₁ ∪ Finset.univ.image e₂)
    (hdisj : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) :
    ∫ z : Fin n → Ω, Φ (z k) (z ∘ e₁) * Φ (z k) (z ∘ e₂)
      ∂(Measure.pi fun _ : Fin n ↦ P) = 0 := by
  have hk_e1 : ∀ i : Fin (r + 1), e₁ i ≠ k := fun i h ↦
    hk (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))
  have hk_e2 : ∀ i : Fin (r + 1), e₂ i ≠ k := fun i h ↦
    hk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩))
  let sp := Equiv.piSplitAt k (fun _ : Fin n ↦ Ω)
  have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ P) k
  let e₁' : Fin (r + 1) ↪ {i : Fin n // i ≠ k} :=
    ⟨fun i ↦ ⟨e₁ i, hk_e1 i⟩, fun i j h ↦ e₁.injective (congrArg Subtype.val h)⟩
  let e₂' : Fin (r + 1) ↪ {i : Fin n // i ≠ k} :=
    ⟨fun i ↦ ⟨e₂ i, hk_e2 i⟩, fun i j h ↦ e₂.injective (congrArg Subtype.val h)⟩
  have hdisj' : Disjoint (Finset.univ.image e₁') (Finset.univ.image e₂') := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hx1
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hx2
    have heq : e₁ i₁ = e₂ i₂ := congrArg Subtype.val (hi₁.trans hi₂.symm)
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, rfl⟩)
      (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ i₂, heq.symm⟩)
  let F : Ω × ({i : Fin n // i ≠ k} → Ω) → ℝ :=
    fun p ↦ Φ p.1 (p.2 ∘ e₁') * Φ p.1 (p.2 ∘ e₂')
  have hF_meas : Measurable F := by
    have m1 : Measurable (fun p : Ω × ({i : Fin n // i ≠ k} → Ω) ↦ Φ p.1 (p.2 ∘ e₁')) :=
      hΦ_meas.comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e₁' i)).comp measurable_snd))
    have m2 : Measurable (fun p : Ω × ({i : Fin n // i ≠ k} → Ω) ↦ Φ p.1 (p.2 ∘ e₂')) :=
      hΦ_meas.comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e₂' i)).comp measurable_snd))
    exact m1.mul m2
  have hF_bd : ∀ p, |F p| ≤ CΦ ^ 2 := fun p ↦ by
    dsimp only [F]; rw [abs_mul, sq]
    exact mul_le_mul (hΦ_bd _ _) (hΦ_bd _ _) (abs_nonneg _)
      ((abs_nonneg (Φ p.1 (p.2 ∘ e₁'))).trans (hΦ_bd _ _))
  have hF_int : Integrable F (P.prod (Measure.pi fun _ : {i : Fin n // i ≠ k} ↦ P)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (CΦ ^ 2) (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hF_bd p)
  have hpt : (fun z : Fin n → Ω ↦ Φ (z k) (z ∘ e₁) * Φ (z k) (z ∘ e₂)) = F ∘ sp := by
    ext z
    have hzk : (sp z).1 = z k := by simp [sp, Equiv.piSplitAt]
    have hze1 : (sp z).2 ∘ e₁' = z ∘ e₁ := by
      ext i; change (sp z).2 ⟨e₁ i, hk_e1 i⟩ = z (e₁ i); simp [sp, Equiv.piSplitAt]
    have hze2 : (sp z).2 ∘ e₂' = z ∘ e₂ := by
      ext i; change (sp z).2 ⟨e₂ i, hk_e2 i⟩ = z (e₂ i); simp [sp, Equiv.piSplitAt]
    dsimp only [F, Function.comp_apply]
    rw [hzk, hze1, hze2]
  rw [hpt, show (∫ z : Fin n → Ω, (F ∘ sp) z ∂(Measure.pi fun _ : Fin n ↦ P)) =
      ∫ p : Ω × ({i : Fin n // i ≠ k} → Ω), F p
        ∂(P.prod (Measure.pi fun _ : {i : Fin n // i ≠ k} ↦ P)) from by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable]
    rfl, integral_prod F hF_int]
  refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
  dsimp only [F]
  let Psub : Measure ({i : Fin n // i ≠ k} → Ω) := Measure.pi fun _ : {i : Fin n // i ≠ k} ↦ P
  let S₁ : Finset {i : Fin n // i ≠ k} := Finset.univ.image e₁'
  let S₂ : Finset {i : Fin n // i ≠ k} := Finset.univ.image e₂'
  let G₁ : (S₁ → Ω) → ℝ := fun u ↦
    Φ ω (fun i ↦ u ⟨e₁' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  let G₂ : (S₂ → Ω) → ℝ := fun u ↦
    Φ ω (fun i ↦ u ⟨e₂' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  have hG₁_meas : Measurable G₁ :=
    (hΦ_meas.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hG₂_meas : Measurable G₂ :=
    (hΦ_meas.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hind : (fun z' : {i : Fin n // i ≠ k} → Ω ↦ G₁ (fun s : S₁ ↦ z' s.1)) ⟂ᵢ[Psub]
      (fun z' : {i : Fin n // i ≠ k} → Ω ↦ G₂ (fun s : S₂ ↦ z' s.1)) :=
    ((iIndepFun_pi (μ := fun _ : {i : Fin n // i ≠ k} ↦ P)
        (X := fun _ (a : Ω) ↦ a) (fun _ ↦ aemeasurable_id)).indepFun_finset S₁ S₂ hdisj'
      measurable_pi_apply).comp hG₁_meas hG₂_meas
  have hmp1 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : {i : Fin n // i ≠ k} ↦ P) e₁'
  have hmp2 := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : {i : Fin n // i ≠ k} ↦ P) e₂'
  have hΦω_meas : Measurable (fun y : Fin (r + 1) → Ω ↦ Φ ω y) :=
    hΦ_meas.comp (measurable_const.prodMk measurable_id)
  have h1_zero : ∫ z' : {i : Fin n // i ≠ k} → Ω, Φ ω (z' ∘ e₁') ∂Psub = 0 := by
    rw [show (∫ z' : {i : Fin n // i ≠ k} → Ω, Φ ω (z' ∘ e₁') ∂Psub) =
        ∫ y : Fin (r + 1) → Ω, Φ ω y ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) from by
      rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hΦω_meas.aestronglyMeasurable]
      rfl]
    exact hmean2 ω
  have h1_mem2 : MemLp (fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₁')) 2 Psub :=
    MemLp.of_bound (hΦω_meas.comp hmp1.measurable).aestronglyMeasurable CΦ
      (.of_forall fun z' ↦ by rw [Real.norm_eq_abs]; exact hΦ_bd _ _)
  have h2_mem2 : MemLp (fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₂')) 2 Psub :=
    MemLp.of_bound (hΦω_meas.comp hmp2.measurable).aestronglyMeasurable CΦ
      (.of_forall fun z' ↦ by rw [Real.norm_eq_abs]; exact hΦ_bd _ _)
  have hind' : (fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₁')) ⟂ᵢ[Psub]
      (fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₂')) := by
    have hm1 : Measurable (fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₁')) :=
      hΦω_meas.comp hmp1.measurable
    have hm2 : Measurable (fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₂')) :=
      hΦω_meas.comp hmp2.measurable
    exact hind
      |> fun h ↦ by
        change (fun z' : {i : Fin n // i ≠ k} → Ω ↦
          Φ ω (fun i ↦ (fun s : S₁ ↦ z' s.1)
            ⟨e₁' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩))
          ⟂ᵢ[Psub]
          (fun z' : {i : Fin n // i ≠ k} → Ω ↦
          Φ ω (fun i ↦ (fun s : S₂ ↦ z' s.1)
            ⟨e₂' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩))
        exact h
  have hcov : cov[fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₁'),
      fun z' : {i : Fin n // i ≠ k} → Ω ↦ Φ ω (z' ∘ e₂'); Psub] = 0 :=
    hind'.covariance_eq_zero h1_mem2 h2_mem2
  rw [covariance_eq_sub h1_mem2 h2_mem2, h1_zero, zero_mul, sub_zero] at hcov
  exact hcov.trans rfl

private lemma card_embedding_filter_eq_on_le {r n : ℕ} (s : Finset (Fin (r + 1)))
    (f : Fin (r + 1) → Fin n) (hf : Set.InjOn f s) :
    (Finset.univ.filter fun e : Fin (r + 1) ↪ Fin n ↦ ∀ i ∈ s, e i = f i).card ≤
      (n - s.card).descFactorial (r + 1 - s.card) := by
  classical
  let φ : {e : Fin (r + 1) ↪ Fin n // ∀ i ∈ s, e i = f i} →
      ({i : Fin (r + 1) // i ∉ s} ↪ {k : Fin n // k ∉ s.image f}) := fun ⟨e, he⟩ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨e i, fun hk ↦ by
        obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hk
        exact hi (e.injective ((he j hj).trans hfj) ▸ hj)⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦ Subtype.ext (e.injective (congrArg Subtype.val hEq))⟩
  have hφ : Function.Injective φ := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hEq ↦ Subtype.ext <|
    DFunLike.ext _ _ fun i ↦ if hi : i ∈ s then (h₁ i hi).trans (h₂ i hi).symm
      else congrArg Subtype.val (DFunLike.congr_fun hEq ⟨i, hi⟩)
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective φ hφ).trans_eq ?_
  rw [Fintype.card_embedding_eq, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Finset.card_image_of_injOn hf]

private lemma card_embedding_not_disjoint_le {r n : ℕ} (e₁ : Fin (r + 1) ↪ Fin n) :
    (Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
      ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)).card ≤
        (r + 1) ^ 2 * (n - 1).descFactorial r := by
  classical
  have hsub : (Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
        ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) ⊆
      Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) ↦
        Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦ ∀ i ∈ ({p.2} : Finset _), e₂ i = e₁ p.1 :=
    fun e₂ he₂ ↦ by
      obtain ⟨k, hk1, hk2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp he₂).2
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp hk1
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp hk2
      exact Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by
          rw [Finset.mem_singleton.mp hi]; exact hi₂.trans hi₁.symm⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
    (Finset.sum_le_sum fun p _ ↦ by
      simpa only [Finset.card_singleton, Nat.add_sub_cancel] using
        card_embedding_filter_eq_on_le {p.2} (fun _ ↦ e₁ p.1)
          (by simp [Set.injOn_singleton])).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

/-- Mean-square $O(n^{-1})$ bound for $\sqrt{n}$ times the sample average of doubly centered
bivariate $U$-statistics `n⁻¹ ∑ k, orderedUStatistic (Φ (z k)) z`. -/
theorem integral_sq_sqrt_mul_avg_orderedUStatistic_bivariate_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r n : ℕ} (hrn : r + 1 ≤ n)
    {Φ : Ω → (Fin (r + 1) → Ω) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    {CΦ : ℝ} (hΦ_bd : ∀ ω y, |Φ ω y| ≤ CΦ)
    (hmean1 : ∀ y : Fin (r + 1) → Ω, ∫ ω, Φ ω y ∂P = 0)
    (hmean2 : ∀ ω : Ω, ∫ y : Fin (r + 1) → Ω, Φ ω y ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) = 0) :
    ∫ z : Fin n → Ω,
        (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      7 * (r + 1 : ℝ) ^ 2 * CΦ ^ 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hne : Nonempty Ω
  swap
  · have : IsEmpty (Fin n → Ω) := ⟨fun z ↦ hne ⟨z ⟨0, by omega⟩⟩⟩
    rw [integral_of_isEmpty]
    positivity
  obtain ⟨ω₀⟩ := hne
  have hCΦ_nn : 0 ≤ CΦ := (abs_nonneg (Φ ω₀ (fun _ ↦ ω₀))).trans (hΦ_bd ω₀ (fun _ ↦ ω₀))
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let E := Fin (r + 1) ↪ Fin n
  let N : ℕ := Fintype.card E
  have hN_eq : N = n.descFactorial (r + 1) := by
    simp only [N, E, Fintype.card_embedding_eq, Fintype.card_fin]
  have hN_pos : 0 < N := hN_eq ▸ Nat.descFactorial_pos.mpr hrn
  have hN_split : N = n * (n - 1).descFactorial r := by
    rw [hN_eq]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    simpa [Nat.add_sub_cancel] using Nat.succ_descFactorial_succ m r
  let Q := (Fin n × E) × (Fin n × E)
  let Q₁ : Finset Q := Finset.univ.filter fun q ↦
    q.1.1 ∈ Finset.univ.image q.1.2 ∪ Finset.univ.image q.2.2 ∧
    q.2.1 ∈ Finset.univ.image q.1.2 ∪ Finset.univ.image q.2.2
  let Q₂ : Finset Q := Finset.univ.filter fun q ↦
    q.1.1 = q.2.1 ∧ q.1.1 ∈ Finset.univ.image q.1.2 ∪ Finset.univ.image q.2.2
  let Q₃ : Finset Q := Finset.univ.filter fun q ↦
    q.1.1 = q.2.1 ∧ ¬ Disjoint (Finset.univ.image q.1.2) (Finset.univ.image q.2.2)
  let Qsurv : Finset Q := (Q₁ ∪ Q₂) ∪ Q₃
  have hQ₁_card : Q₁.card ≤ 4 * (r + 1) ^ 2 * N ^ 2 := by
    let T := (e : E × E) × ↥((Finset.univ.image e.1 ∪ Finset.univ.image e.2) ×ˢ
      (Finset.univ.image e.1 ∪ Finset.univ.image e.2))
    have hinj : Function.Injective (fun q : Q₁ ↦
        (⟨(q.1.1.2, q.1.2.2), ⟨(q.1.1.1, q.1.2.1), Finset.mk_mem_product
          (Finset.mem_filter.mp q.2).2.1 (Finset.mem_filter.mp q.2).2.2⟩⟩ : T)) := by
      rintro ⟨⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩, h1⟩ ⟨⟨⟨k₁', e₁'⟩, ⟨k₂', e₂'⟩⟩, h2⟩ hEq
      have hfst := Sigma.ext_iff.mp hEq
      have he1 : e₁ = e₁' := congrArg Prod.fst hfst.1
      have he2 : e₂ = e₂' := congrArg Prod.snd hfst.1
      subst he1 he2
      have hsnd := congrArg Subtype.val (eq_of_heq hfst.2)
      have hk1 : k₁ = k₁' := congrArg Prod.fst hsnd
      have hk2 : k₂ = k₂' := congrArg Prod.snd hsnd
      subst hk1 hk2
      rfl
    calc Q₁.card = Fintype.card Q₁ := (Fintype.card_coe Q₁).symm
      _ ≤ Fintype.card T := Fintype.card_le_of_injective _ hinj
      _ = ∑ e : E × E, ((Finset.univ.image e.1 ∪ Finset.univ.image e.2).card) ^ 2 := by
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Fintype.card_coe, Finset.card_product, sq]
      _ ≤ ∑ _ : E × E, (2 * (r + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ Nat.pow_le_pow_left ?_ 2
          calc (Finset.univ.image e.1 ∪ Finset.univ.image e.2).card
              ≤ (Finset.univ.image e.1).card + (Finset.univ.image e.2).card :=
                Finset.card_union_le _ _
            _ ≤ (r + 1) + (r + 1) :=
                add_le_add (Finset.card_image_le.trans_eq (by simp))
                  (Finset.card_image_le.trans_eq (by simp))
            _ = 2 * (r + 1) := by ring
      _ = 4 * (r + 1) ^ 2 * N ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          change (N * N) * (2 * (r + 1)) ^ 2 = 4 * (r + 1) ^ 2 * N ^ 2
          ring
  have hQ₂_card : Q₂.card ≤ 2 * (r + 1) ^ 2 * N ^ 2 := by
    let T := (e : E × E) × ↥(Finset.univ.image e.1 ∪ Finset.univ.image e.2)
    have hinj : Function.Injective (fun q : Q₂ ↦
        (⟨(q.1.1.2, q.1.2.2), ⟨q.1.1.1, (Finset.mem_filter.mp q.2).2.2⟩⟩ : T)) := by
      rintro ⟨⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩, h1⟩ ⟨⟨⟨k₁', e₁'⟩, ⟨k₂', e₂'⟩⟩, h2⟩ hEq
      have hfst := Sigma.ext_iff.mp hEq
      have he1 : e₁ = e₁' := congrArg Prod.fst hfst.1
      have he2 : e₂ = e₂' := congrArg Prod.snd hfst.1
      subst he1 he2
      have hk1 : k₁ = k₁' := congrArg Subtype.val (eq_of_heq hfst.2)
      have hk12 : k₁ = k₂ := (Finset.mem_filter.mp h1).2.1
      have hk12' : k₁' = k₂' := (Finset.mem_filter.mp h2).2.1
      subst hk1 hk12 hk12'
      rfl
    calc Q₂.card = Fintype.card Q₂ := (Fintype.card_coe Q₂).symm
      _ ≤ Fintype.card T := Fintype.card_le_of_injective _ hinj
      _ = ∑ e : E × E, (Finset.univ.image e.1 ∪ Finset.univ.image e.2).card := by
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl fun e _ ↦ Fintype.card_coe _
      _ ≤ ∑ _ : E × E, 2 * (r + 1) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          calc (Finset.univ.image e.1 ∪ Finset.univ.image e.2).card
              ≤ (Finset.univ.image e.1).card + (Finset.univ.image e.2).card :=
                Finset.card_union_le _ _
            _ ≤ (r + 1) + (r + 1) :=
                add_le_add (Finset.card_image_le.trans_eq (by simp))
                  (Finset.card_image_le.trans_eq (by simp))
            _ = 2 * (r + 1) := by ring
      _ = 2 * (r + 1) * N ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          change (N * N) * (2 * (r + 1)) = 2 * (r + 1) * N ^ 2
          ring
      _ ≤ 2 * (r + 1) ^ 2 * N ^ 2 := by
          gcongr; exact Nat.le_self_pow two_ne_zero (r + 1)
  have hQ₃_card : Q₃.card ≤ (r + 1) ^ 2 * N ^ 2 := by
    let ov (e₁ : E) : Finset E :=
      Finset.univ.filter fun e₂ : E ↦ ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)
    let T := (k : Fin n) × (e₁ : E) × ↥(ov e₁)
    have hinj : Function.Injective (fun q : Q₃ ↦
        (⟨q.1.1.1, ⟨q.1.1.2, ⟨q.1.2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp q.2).2.2⟩⟩⟩⟩ : T)) := by
      rintro ⟨⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩, h1⟩ ⟨⟨⟨k₁', e₁'⟩, ⟨k₂', e₂'⟩⟩, h2⟩ hEq
      have h1' := Sigma.ext_iff.mp hEq
      have hk1 : k₁ = k₁' := h1'.1
      subst hk1
      have h2' := Sigma.ext_iff.mp (eq_of_heq h1'.2)
      have he1 : e₁ = e₁' := h2'.1
      subst he1
      have he2 : e₂ = e₂' := congrArg Subtype.val (eq_of_heq h2'.2)
      have hk12 : k₁ = k₂ := (Finset.mem_filter.mp h1).2.1
      have hk12' : k₁ = k₂' := (Finset.mem_filter.mp h2).2.1
      subst he2 hk12 hk12'
      rfl
    calc Q₃.card = Fintype.card Q₃ := (Fintype.card_coe Q₃).symm
      _ ≤ Fintype.card T := Fintype.card_le_of_injective _ hinj
      _ = ∑ _ : Fin n, ∑ e₁ : E, (ov e₁).card := by simp [T]
      _ ≤ ∑ _ : Fin n, ∑ _ : E, (r + 1) ^ 2 * (n - 1).descFactorial r :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun e₁ _ ↦
            card_embedding_not_disjoint_le e₁
      _ = (r + 1) ^ 2 * (N * (n * (n - 1).descFactorial r)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          change n * (N * ((r + 1) ^ 2 * (n - 1).descFactorial r)) =
            (r + 1) ^ 2 * (N * (n * (n - 1).descFactorial r))
          ring
      _ = (r + 1) ^ 2 * N ^ 2 := by rw [← hN_split]; ring
  have hQsurv_card : Qsurv.card ≤ 7 * (r + 1) ^ 2 * N ^ 2 := by
    calc Qsurv.card ≤ (Q₁ ∪ Q₂).card + Q₃.card := Finset.card_union_le _ _
      _ ≤ (Q₁.card + Q₂.card) + Q₃.card := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ 4 * (r + 1) ^ 2 * N ^ 2 + 2 * (r + 1) ^ 2 * N ^ 2 + (r + 1) ^ 2 * N ^ 2 :=
          add_le_add (add_le_add hQ₁_card hQ₂_card) hQ₃_card
      _ = 7 * (r + 1) ^ 2 * N ^ 2 := by ring
  have hzero : ∀ q ∈ Finset.univ \ Qsurv,
      ∫ z : Fin n → Ω, Φ (z q.1.1) (z ∘ q.1.2) * Φ (z q.2.1) (z ∘ q.2.2) ∂Pn = 0 := by
    rintro ⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩ hq
    have hnot : ¬ (⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩ : Q) ∈ Qsurv := (Finset.mem_sdiff.mp hq).2
    by_cases hk1_mem : k₁ ∈ insert k₂ (Finset.univ.image e₁ ∪ Finset.univ.image e₂)
    · by_cases hk2_mem : k₂ ∈ insert k₁ (Finset.univ.image e₁ ∪ Finset.univ.image e₂)
      · rcases Finset.mem_insert.mp hk1_mem with rfl | hk1_u
        · have hdisj : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂) := by
            by_contra hnd
            exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, rfl, hnd⟩))
          have hk1_nu : k₁ ∉ Finset.univ.image e₁ ∪ Finset.univ.image e₂ := fun hu ↦
            hnot (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hu⟩)))
          exact integral_bivariate_prod_eq_zero_of_diag_disjoint P hΦ_meas hΦ_bd hmean2
            k₁ e₁ e₂ hk1_nu hdisj
        · rcases Finset.mem_insert.mp hk2_mem with hk21 | hk2_u
          · exfalso
            exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk21.symm, hk21 ▸ hk1_u⟩)))
          · exfalso
            exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1_u, hk2_u⟩)))
      · have hcomm : (fun z : Fin n → Ω ↦ Φ (z k₁) (z ∘ e₁) * Φ (z k₂) (z ∘ e₂)) =
            fun z ↦ Φ (z k₂) (z ∘ e₂) * Φ (z k₁) (z ∘ e₁) :=
          funext fun z ↦ mul_comm _ _
        rw [hcomm]
        exact integral_bivariate_prod_eq_zero_of_singleton_first P hΦ_meas hΦ_bd hmean1
          k₂ k₁ e₂ e₁ (by simpa only [Finset.union_comm] using hk2_mem)
    · exact integral_bivariate_prod_eq_zero_of_singleton_first P hΦ_meas hΦ_bd hmean1
        k₁ k₂ e₁ e₂ hk1_mem
  have hint_q : ∀ q : Q, Integrable
      (fun z : Fin n → Ω ↦ Φ (z q.1.1) (z ∘ q.1.2) * Φ (z q.2.1) (z ∘ q.2.2)) Pn := fun q ↦ by
    have hm1 : Measurable (fun z : Fin n → Ω ↦ Φ (z q.1.1) (z ∘ q.1.2)) :=
      show Measurable (Function.uncurry Φ ∘ fun z : Fin n → Ω ↦ (z q.1.1, z ∘ q.1.2)) from
        hΦ_meas.comp ((measurable_pi_apply q.1.1).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (q.1.2 i)))
    have hm2 : Measurable (fun z : Fin n → Ω ↦ Φ (z q.2.1) (z ∘ q.2.2)) :=
      show Measurable (Function.uncurry Φ ∘ fun z : Fin n → Ω ↦ (z q.2.1, z ∘ q.2.2)) from
        hΦ_meas.comp ((measurable_pi_apply q.2.1).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (q.2.2 i)))
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable (CΦ ^ 2) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hΦ_bd _ _) (hΦ_bd _ _) (abs_nonneg _) hCΦ_nn
  have hsq_eq : ∀ z : Fin n → Ω,
      (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)) ^ 2 =
      (n : ℝ) / ((n : ℝ) ^ 2 * (N : ℝ) ^ 2) *
        ∑ q : Q, Φ (z q.1.1) (z ∘ q.1.2) * Φ (z q.2.1) (z ∘ q.2.2) := fun z ↦ by
    have hinner : (n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z =
        ((n : ℝ) * (N : ℝ))⁻¹ * ∑ p : Fin n × E, Φ (z p.1) (z ∘ p.2) := by
      simp_rw [orderedUStatistic_def, smul_eq_mul]
      rw [← Finset.mul_sum, ← Fintype.sum_prod_type']
      change (n : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ p : Fin n × E, Φ (z p.1) (z ∘ p.2)) = _
      ring
    rw [hinner, mul_pow, Real.sq_sqrt hn_pos.le, mul_pow, sq (∑ p : Fin n × E, Φ (z p.1) (z ∘ p.2)),
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    ring
  simp_rw [hsq_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hint_q q,
    ← Finset.sum_sdiff (Finset.subset_univ Qsurv), Finset.sum_eq_zero hzero, zero_add]
  have hsum_bd : ∑ q ∈ Qsurv,
      ∫ z : Fin n → Ω, Φ (z q.1.1) (z ∘ q.1.2) * Φ (z q.2.1) (z ∘ q.2.2) ∂Pn ≤
      (7 * (r + 1 : ℝ) ^ 2 * (N : ℝ) ^ 2) * CΦ ^ 2 := by
    have hterm_bd : ∀ q ∈ Qsurv,
        ∫ z : Fin n → Ω, Φ (z q.1.1) (z ∘ q.1.2) * Φ (z q.2.1) (z ∘ q.2.2) ∂Pn ≤ CΦ ^ 2 :=
      fun q _ ↦ (integral_mono (hint_q q) (integrable_const (CΦ ^ 2)) fun z ↦
        (le_abs_self _).trans <| by
          rw [abs_mul, sq]
          exact mul_le_mul (hΦ_bd _ _) (hΦ_bd _ _) (abs_nonneg _) hCΦ_nn).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    refine (Finset.sum_le_sum hterm_bd).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (Qsurv.card : ℝ) ≤ 7 * (r + 1 : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
      exact_mod_cast hQsurv_card
    exact mul_le_mul_of_nonneg_right hcardR (sq_nonneg CΦ)
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  calc (n : ℝ) / ((n : ℝ) ^ 2 * (N : ℝ) ^ 2) *
        ∑ q ∈ Qsurv, ∫ z : Fin n → Ω, Φ (z q.1.1) (z ∘ q.1.2) * Φ (z q.2.1) (z ∘ q.2.2) ∂Pn
      ≤ (n : ℝ) / ((n : ℝ) ^ 2 * (N : ℝ) ^ 2) * ((7 * (r + 1 : ℝ) ^ 2 * (N : ℝ) ^ 2) * CΦ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = 7 * (r + 1 : ℝ) ^ 2 * CΦ ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne', hN_posR.ne']

/-- Convergence in probability to `0` for $\sqrt{n}$ times the sample average of doubly centered
bivariate $U$-statistics. -/
theorem tendsto_measureReal_abs_avg_orderedUStatistic_bivariate_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ)
    {Φ : Ω → (Fin (r + 1) → Ω) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    {CΦ : ℝ} (hΦ_bd : ∀ ω y, |Φ ω y| ≤ CΦ)
    (hmean1 : ∀ y : Fin (r + 1) → Ω, ∫ ω, Φ ω y ∂P = 0)
    (hmean2 : ∀ ω : Ω, ∫ y : Fin (r + 1) → Ω, Φ ω y ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω |
          ε ≤ |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)|})
      atTop (𝓝 0) := by
  let Pn := fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ P
  let F := fun (n : ℕ) (z : Fin n → Ω) ↦
    √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)
  have hF_mem : ∀ n : ℕ, MemLp (F n) 2 (Pn n) := fun n ↦ by
    have hmeas : Measurable (F n) := by
      refine measurable_const.mul (measurable_const.mul
        (Finset.measurable_fun_sum Finset.univ fun k _ ↦ ?_))
      rw [show (fun z : Fin n → Ω ↦ orderedUStatistic (Φ (z k)) z) = fun z ↦
          ((Fintype.card (Fin (r + 1) ↪ Fin n) : ℝ)⁻¹) * ∑ e : Fin (r + 1) ↪ Fin n,
            Φ (z k) (z ∘ e) from
        funext fun z ↦ by rw [orderedUStatistic_def, smul_eq_mul]]
      exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
        show Measurable (Function.uncurry Φ ∘ fun z : Fin n → Ω ↦ (z k, z ∘ e)) from
          hΦ_meas.comp ((measurable_pi_apply k).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))))
    by_cases hne : Nonempty Ω
    · obtain ⟨ω₀⟩ := hne
      have hCΦ_nn : 0 ≤ CΦ := (abs_nonneg (Φ ω₀ (fun _ ↦ ω₀))).trans (hΦ_bd ω₀ (fun _ ↦ ω₀))
      refine MemLp.of_bound hmeas.aestronglyMeasurable (√(n : ℝ) * CΦ) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg n)
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hCΦ_nn]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
        have hU_bd : ∀ k : Fin n, |orderedUStatistic (Φ (z k)) z| ≤ CΦ := fun k ↦ by
          by_cases hneE : Nonempty (Fin (r + 1) ↪ Fin n)
          · rw [orderedUStatistic_def, smul_eq_mul, abs_mul,
              abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))]
            refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (by positivity)).trans ?_
            exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hΦ_bd _ _)
              (by positivity)).trans_eq <| by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  inv_mul_cancel_left₀ (Nat.cast_pos.mpr Fintype.card_pos).ne']
          · have : IsEmpty (Fin (r + 1) ↪ Fin n) := not_nonempty_iff.mp hneE
            rw [orderedUStatistic_of_isEmpty, abs_zero]
            exact hCΦ_nn
        calc (n : ℝ)⁻¹ * |∑ k : Fin n, orderedUStatistic (Φ (z k)) z|
            ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |orderedUStatistic (Φ (z k)) z| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, CΦ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hU_bd k) (by positivity)
          _ = CΦ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hn_pos.ne']
    · refine MemLp.of_bound hmeas.aestronglyMeasurable 0 (.of_forall fun z ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F]
      · exact absurd ⟨z ⟨0, Nat.pos_of_ne_zero hn0⟩⟩ hne
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ z : Fin n → Ω, (F n z) ^ 2 ∂(Pn n)) atTop (𝓝 0) := by
    let C : ℝ := 7 * (r + 1 : ℝ) ^ 2 * CΦ ^ 2
    refine squeeze_zero' (g := fun n : ℕ ↦ C / (n : ℝ))
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    exact integral_sq_sqrt_mul_avg_orderedUStatistic_bivariate_le P hn hΦ_meas hΦ_bd hmean1 hmean2
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [zero_div] using hint_lim.div_const (ε ^ 2))
  refine ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) ?_
  simpa only [Real.norm_eq_abs, sq_abs] using TauCeti.meas_ge_le_integral_norm_sq_div_sq
    ((memLp_two_iff_integrable_sq_norm (hF_mem n).aestronglyMeasurable).mp (hF_mem n)) hε

private lemma orderedUStatistic_symmetrize {Ω : Type*} {d m : ℕ}
    (g : (Fin d → Ω) → ℝ) (z : Fin m → Ω) :
    orderedUStatistic (fun y : Fin d → Ω ↦
        (d.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin d), g (y ∘ π)) z =
      orderedUStatistic g z := by
  by_cases hne : Nonempty (Fin d ↪ Fin m)
  · rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ π : Equiv.Perm (Fin d),
        (∑ e : Fin d ↪ Fin m, g ((z ∘ e) ∘ π)) = ∑ e : Fin d ↪ Fin m, g (z ∘ e) := fun π ↦ by
      let φ : (Fin d ↪ Fin m) ≃ (Fin d ↪ Fin m) :=
        { toFun := fun e ↦ π.toEmbedding.trans e
          invFun := fun e ↦ π.symm.toEmbedding.trans e
          left_inv := fun e ↦ DFunLike.ext _ _ fun i ↦ by simp
          right_inv := fun e ↦ DFunLike.ext _ _ fun i ↦ by simp }
      exact Fintype.sum_equiv φ (fun e ↦ g ((z ∘ e) ∘ π)) (fun e ↦ g (z ∘ e))
        fun e ↦ congrArg g (funext fun i ↦ rfl)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]
  · have : IsEmpty (Fin d ↪ Fin m) := not_nonempty_iff.mp hne
    rw [orderedUStatistic_of_isEmpty, orderedUStatistic_of_isEmpty]

private lemma integral_symmetrize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ) {g : (Fin d → Ω) → ℝ}
    (hg : Integrable g (Measure.pi fun _ ↦ P)) :
    (∫ y : Fin d → Ω,
        (d.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin d), g (y ∘ π)
        ∂(Measure.pi fun _ : Fin d ↦ P)) =
      ∫ y : Fin d → Ω, g y ∂(Measure.pi fun _ : Fin d ↦ P) := by
  let πP := Measure.pi fun _ : Fin d ↦ P
  have hmp_π : ∀ π : Equiv.Perm (Fin d),
      MeasurePreserving (fun y : Fin d → Ω ↦ y ∘ π) πP πP := fun π ↦ by
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin d ↦ P) π.symm
    have heq_f : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ Ω) π.symm) =
        fun y : Fin d → Ω ↦ y ∘ π := by
      ext y i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    exact heq_f ▸ hmp
  have hint_π : ∀ π : Equiv.Perm (Fin d), Integrable (fun y : Fin d → Ω ↦ g (y ∘ π)) πP :=
    fun π ↦ (hmp_π π).integrable_comp_of_integrable hg
  rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦ hint_π π]
  have heq : ∀ π : Equiv.Perm (Fin d),
      (∫ y : Fin d → Ω, g (y ∘ π) ∂πP) = ∫ y : Fin d → Ω, g y ∂πP := fun π ↦ by
    have hmap_aem : AEStronglyMeasurable g (πP.map fun y : Fin d → Ω ↦ y ∘ π) := by
      rw [(hmp_π π).map_eq]; exact hg.aestronglyMeasurable
    have him := integral_map (hmp_π π).measurable.aemeasurable hmap_aem
    rw [(hmp_π π).map_eq] at him
    exact him.symm
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]

/-- Uniform fourth-moment concentration across all sample coordinates `k : Fin n` for the
$d$-fold empirical $V$-statistic `(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e)`. -/
theorem tendsto_measureReal_exists_abs_empVStat_sub_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
    {g : Ω → (Fin d → Ω) → ℝ} (hg_meas : Measurable (Function.uncurry g))
    {Cg : ℝ} (hg_bd : ∀ ω y, |g ω y| ≤ Cg) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ∃ k : Fin n,
          ε ≤ |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) -
            ∫ y : Fin d → Ω, g (z k) y ∂(Measure.pi fun _ : Fin d ↦ P)|})
      atTop (𝓝 0) := by
  let πd : Measure (Fin d → Ω) := Measure.pi fun _ : Fin d ↦ P
  let μ : Ω → ℝ := fun ω ↦ ∫ y : Fin d → Ω, g ω y ∂πd
  rcases eq_or_ne d 0 with rfl | hd0
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    have hempty : {z : Fin n → Ω | ∃ k : Fin n,
        ε ≤ |(n : ℝ)⁻¹ ^ 0 * ∑ e : Fin 0 → Fin n, g (z k) (z ∘ e) -
          ∫ y : Fin 0 → Ω, g (z k) y ∂(Measure.pi fun _ : Fin 0 ↦ P)|} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
      intro k
      have hsum : (∑ e : Fin 0 → Fin n, g (z k) (z ∘ e)) = g (z k) Fin.elim0 := by
        rw [Finset.sum_eq_single Fin.elim0 (fun e _ hne ↦
          absurd (funext fun i ↦ Fin.elim0 i) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
        exact congrArg (g (z k)) (funext fun i ↦ Fin.elim0 i)
      have hμ : (∫ y : Fin 0 → Ω, g (z k) y ∂(Measure.pi fun _ : Fin 0 ↦ P)) =
          g (z k) Fin.elim0 := by
        rw [show (fun y : Fin 0 → Ω ↦ g (z k) y) = fun _ ↦ g (z k) Fin.elim0 from
          funext fun y ↦ congrArg (g (z k)) (funext fun i ↦ Fin.elim0 i),
          integral_const, probReal_univ, one_smul]
      rw [pow_zero, one_mul, hsum, hμ, sub_self, abs_zero]
      exact hε
    simp only [hempty, measureReal_empty]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    by_cases hne : Nonempty Ω
    swap
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have : IsEmpty (Fin n → Ω) := ⟨fun z ↦ hne ⟨z ⟨0, hn⟩⟩⟩
      simp [Set.eq_empty_of_isEmpty]
    obtain ⟨ω₀⟩ := hne
    have hCg_nn : 0 ≤ Cg := (abs_nonneg (g ω₀ fun _ ↦ ω₀)).trans (hg_bd ω₀ fun _ ↦ ω₀)
    let gsym : Ω → (Fin d → Ω) → ℝ := fun ω y ↦
      (d.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin d), g ω (y ∘ π)
    have hgsym_sym : ∀ ω, IsSymmetricKernel (gsym ω) := fun ω e y ↦ by
      dsimp only [gsym]
      congr 1
      let φ : Equiv.Perm (Fin d) ≃ Equiv.Perm (Fin d) :=
        { toFun := fun π ↦ e * π
          invFun := fun π ↦ e⁻¹ * π
          left_inv := fun π ↦ inv_mul_cancel_left e π
          right_inv := fun π ↦ mul_inv_cancel_left e π }
      exact Fintype.sum_equiv φ (fun π ↦ g ω ((y ∘ e) ∘ π)) (fun π ↦ g ω (y ∘ π))
        fun π ↦ congrArg (g ω) (funext fun i ↦ rfl)
    have hgsym_bd : ∀ ω y, |gsym ω y| ≤ Cg := fun ω y ↦ by
      dsimp only [gsym]
      have hfac_nn : (0 : ℝ) ≤ (d.factorial : ℝ)⁻¹ := by positivity
      rw [abs_mul, abs_of_nonneg hfac_nn]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hfac_nn).trans ?_
      have hsum_bd : (∑ π : Equiv.Perm (Fin d), |g ω (y ∘ π)|) ≤ (d.factorial : ℝ) * Cg := by
        calc ∑ π : Equiv.Perm (Fin d), |g ω (y ∘ π)|
            ≤ ∑ _ : Equiv.Perm (Fin d), Cg := Finset.sum_le_sum fun π _ ↦ hg_bd ω (y ∘ π)
          _ = (d.factorial : ℝ) * Cg := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul]
      have hne0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      exact (mul_le_mul_of_nonneg_left hsum_bd hfac_nn).trans_eq (inv_mul_cancel_left₀ hne0 Cg)
    have hg_int : ∀ ω, Integrable (g ω) πd := fun ω ↦
      Integrable.of_bound
        (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        Cg (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bd ω y)
    have hμ_eq : ∀ ω, (∫ y : Fin d → Ω, gsym ω y ∂πd) = μ ω := fun ω ↦
      integral_symmetrize P d (hg_int ω)
    have hgsym_meas : ∀ ω, Measurable (gsym ω) := fun ω ↦
      measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun π _ ↦
        (hg_meas.comp (measurable_const.prodMk measurable_id)).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (π i)))
    let C4 : ℝ := 7 * (d : ℝ) ^ 6 * (2 * Cg) ^ 4 / (ε / 2) ^ 4
    have hC4_nn : 0 ≤ C4 := by positivity
    have hbound : ∀ m : ℕ, d ≤ m → ∀ ω : Ω,
        (Measure.pi fun _ : Fin m ↦ P).real
          {z' : Fin m → Ω | ε / 2 ≤ |orderedUStatistic (g ω) z' - μ ω|} ≤
          C4 / (m : ℝ) ^ 2 := by
      intro m hdm ω
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hmem4 : MemLp (gsym ω) 4 πd :=
        MemLp.of_bound (hgsym_meas ω).aestronglyMeasurable Cg (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact hgsym_bd ω y)
      have hint4 := integral_empiricalUStat_sub_pow_four_pi_le P hd hdm (hgsym_meas ω) hmem4
      rw [hμ_eq ω] at hint4
      have hker4 : (∫ y : Fin d → Ω, (gsym ω y - μ ω) ^ 4 ∂πd) ≤ (2 * Cg) ^ 4 := by
        have hμ_bd : |μ ω| ≤ Cg :=
          (norm_integral_le_integral_norm _).trans <|
            (integral_mono (hg_int ω).norm (integrable_const Cg) fun y ↦ by
              rw [Real.norm_eq_abs]; exact hg_bd ω y).trans_eq <| by
                rw [integral_const, probReal_univ, one_smul]
        have hint_sub : Integrable (fun y : Fin d → Ω ↦ (gsym ω y - μ ω) ^ 4) πd :=
          (hmem4.sub (memLp_const (μ ω))).integrable_norm_pow (by decide : (4 : ℕ) ≠ 0) |>.congr
            (.of_forall fun y ↦ by
              change ‖gsym ω y - μ ω‖ ^ 4 = (gsym ω y - μ ω) ^ 4
              rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
        refine (integral_mono hint_sub (integrable_const ((2 * Cg) ^ 4)) fun y ↦ ?_).trans_eq <|
          by rw [integral_const, probReal_univ, one_smul]
        have habs : |gsym ω y - μ ω| ≤ 2 * Cg :=
          (abs_sub _ _).trans (add_le_add (hgsym_bd ω y) hμ_bd |>.trans_eq (by ring))
        have h4 : (gsym ω y - μ ω) ^ 4 = |gsym ω y - μ ω| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [h4]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 4
      have hcoeff : 3 * (d : ℝ) ^ 4 / (m : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (m : ℝ) ^ 3 ≤
          7 * (d : ℝ) ^ 6 / (m : ℝ) ^ 2 := by
        have hd46 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 6 :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hd) (by decide)
        have h1 : 3 * (d : ℝ) ^ 4 / (m : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 6 / (m : ℝ) ^ 2 := by gcongr
        have hm23 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega : 1 ≤ m)) (by decide)
        have h2 : 4 * (d : ℝ) ^ 6 / (m : ℝ) ^ 3 ≤ 4 * (d : ℝ) ^ 6 / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hm_pos 2) hm23
        exact (add_le_add h1 h2).trans_eq (by ring)
      have hint_emp :
          ∫ z' : Fin m → Ω, (orderedUStatistic (g ω) z' - μ ω) ^ 4
            ∂(Measure.pi fun _ : Fin m ↦ P) ≤
          7 * (d : ℝ) ^ 6 * (2 * Cg) ^ 4 / (m : ℝ) ^ 2 := by
        have heq_ord : ∀ z' : Fin m → Ω,
            empiricalUStat d (gsym ω) z' = orderedUStatistic (g ω) z' := fun z' ↦
          (empiricalUStat_eq_orderedUStatistic (hgsym_sym ω) z').trans
            (orderedUStatistic_symmetrize (g ω) z')
        simp_rw [← heq_ord]
        calc ∫ z' : Fin m → Ω, (empiricalUStat d (gsym ω) z' - μ ω) ^ 4
              ∂(Measure.pi fun _ : Fin m ↦ P)
            ≤ (3 * (d : ℝ) ^ 4 / (m : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (m : ℝ) ^ 3) *
                ∫ y : Fin d → Ω, (gsym ω y - μ ω) ^ 4 ∂πd := hint4
          _ ≤ (7 * (d : ℝ) ^ 6 / (m : ℝ) ^ 2) * (2 * Cg) ^ 4 :=
              mul_le_mul hcoeff hker4 (integral_nonneg fun _ ↦ by positivity) (by positivity)
          _ = 7 * (d : ℝ) ^ 6 * (2 * Cg) ^ 4 / (m : ℝ) ^ 2 := by ring
      let Pm := Measure.pi fun _ : Fin m ↦ P
      have hU_meas : Measurable (fun z' : Fin m → Ω ↦ orderedUStatistic (g ω) z' - μ ω) := by
        rw [show (fun z' : Fin m → Ω ↦ orderedUStatistic (g ω) z' - μ ω) = fun z' ↦
            ((Fintype.card (Fin d ↪ Fin m) : ℝ)⁻¹ * ∑ e : Fin d ↪ Fin m, g ω (z' ∘ e)) - μ ω
          from funext fun z' ↦ by rw [orderedUStatistic_def, smul_eq_mul]]
        exact (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
          (hg_meas.comp (measurable_const.prodMk measurable_id)).comp
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)))).sub measurable_const
      have hU_mem4 : MemLp (fun z' : Fin m → Ω ↦ orderedUStatistic (g ω) z' - μ ω) 4 Pm :=
        MemLp.of_bound hU_meas.aestronglyMeasurable (2 * Cg) (.of_forall fun z' ↦ by
          rw [Real.norm_eq_abs]
          have hord_bd : |orderedUStatistic (g ω) z'| ≤ Cg := by
            have hneE : Nonempty (Fin d ↪ Fin m) :=
              ⟨⟨Fin.castLE hdm, Fin.castLE_injective hdm⟩⟩
            rw [orderedUStatistic_def, smul_eq_mul, abs_mul,
              abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))]
            calc (Fintype.card (Fin d ↪ Fin m) : ℝ)⁻¹ * |∑ e : Fin d ↪ Fin m, g ω (z' ∘ e)|
                ≤ (Fintype.card (Fin d ↪ Fin m) : ℝ)⁻¹ * ∑ e : Fin d ↪ Fin m, |g ω (z' ∘ e)| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                    (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ ≤ (Fintype.card (Fin d ↪ Fin m) : ℝ)⁻¹ * ∑ _ : Fin d ↪ Fin m, Cg :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hg_bd ω (z' ∘ e))
                    (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ = Cg := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                    inv_mul_cancel_left₀ (Nat.cast_pos.mpr Fintype.card_pos).ne']
          have hμ_bd : |μ ω| ≤ Cg :=
            (norm_integral_le_integral_norm _).trans <|
              (integral_mono (hg_int ω).norm (integrable_const Cg) fun y ↦ by
                rw [Real.norm_eq_abs]; exact hg_bd ω y).trans_eq <| by
                  rw [integral_const, probReal_univ, one_smul]
          exact (abs_sub _ _).trans (add_le_add hord_bd hμ_bd |>.trans_eq (by ring)))
      have hint_pow4 : Integrable
          (fun z' : Fin m → Ω ↦ (orderedUStatistic (g ω) z' - μ ω) ^ 4) Pm :=
        (hU_mem4.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)).congr
          (.of_forall fun z' ↦ by
            change ‖orderedUStatistic (g ω) z' - μ ω‖ ^ 4 =
              (orderedUStatistic (g ω) z' - μ ω) ^ 4
            rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])
      have hsub : {z' : Fin m → Ω | ε / 2 ≤ |orderedUStatistic (g ω) z' - μ ω|} ⊆
          {z' : Fin m → Ω | (ε / 2) ^ 4 ≤ (orderedUStatistic (g ω) z' - μ ω) ^ 4} := by
        intro z' hz'
        rw [Set.mem_ofPred_eq] at hz' ⊢
        rw [← show |orderedUStatistic (g ω) z' - μ ω| ^ 4 =
            (orderedUStatistic (g ω) z' - μ ω) ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
        exact pow_le_pow_left₀ (by positivity) hz' 4
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun _ ↦ by positivity) hint_pow4 ((ε / 2) ^ 4)
      have he4_pos : (0 : ℝ) < (ε / 2) ^ 4 := by positivity
      calc Pm.real {z' : Fin m → Ω | ε / 2 ≤ |orderedUStatistic (g ω) z' - μ ω|}
          ≤ Pm.real {z' : Fin m → Ω | (ε / 2) ^ 4 ≤ (orderedUStatistic (g ω) z' - μ ω) ^ 4} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (∫ z' : Fin m → Ω, (orderedUStatistic (g ω) z' - μ ω) ^ 4 ∂Pm) / (ε / 2) ^ 4 := by
            rw [le_div_iff₀ he4_pos, mul_comm]; exact hmk
        _ ≤ (7 * (d : ℝ) ^ 6 * (2 * Cg) ^ 4 / (m : ℝ) ^ 2) / (ε / 2) ^ 4 :=
            div_le_div_of_nonneg_right hint_emp he4_pos.le
        _ = C4 / (m : ℝ) ^ 2 := by dsimp only [C4]; ring
    let N₀ : ℕ := max (d + 1) (Nat.ceil (4 * (d + 1 : ℝ) ^ 2 * Cg / ε) + 2)
    refine squeeze_zero' (g := fun n : ℕ ↦ (n : ℝ) * (C4 / ((n : ℝ) - 1) ^ 2))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with n hn
      have hdn : d + 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdiag : 2 * (d + 1 : ℝ) ^ 2 * Cg / (n : ℝ) ≤ ε / 2 := by
        have hn_ge : 4 * (d + 1 : ℝ) ^ 2 * Cg / ε ≤ n :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by
            have : Nat.ceil (4 * (d + 1 : ℝ) ^ 2 * Cg / ε) + 2 ≤ n :=
              le_trans (le_max_right _ _) hn
            omega : Nat.ceil (4 * (d + 1 : ℝ) ^ 2 * Cg / ε) ≤ n))
        rw [div_le_iff₀ hε] at hn_ge
        rw [div_le_div_iff₀ hn_pos zero_lt_two]
        linarith
      let m : ℕ := n - 1
      have hm_eq : m + 1 = n := Nat.sub_add_cancel (by omega)
      have hdm : d ≤ m := by omega
      let Pn := Measure.pi fun _ : Fin n ↦ P
      have hcoord : ∀ k : Fin n,
          Pn.real {z : Fin n → Ω |
              ε ≤ |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) - μ (z k)|} ≤
            C4 / ((n : ℝ) - 1) ^ 2 := fun k ↦ by
        have hsub_k :
            {z : Fin n → Ω |
              ε ≤ |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) - μ (z k)|} ⊆
            {z : Fin n → Ω |
              ε / 2 ≤ |orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i) -
                μ (z k)|} := by
          intro z hz
          rw [Set.mem_ofPred_eq] at hz ⊢
          have hd_err := abs_empVStat_sub_orderedUStatistic_le hd hdn g hCg_nn hg_bd k z
          have htri : |((n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e)) - μ (z k)| ≤
              |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) -
                orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i)| +
              |orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i) -
                μ (z k)| := by
            simpa only [sub_add_sub_cancel] using abs_add_le
              ((n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) -
                orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i))
              (orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i) - μ (z k))
          linarith
        let sp := Equiv.piSplitAt k (fun _ : Fin n ↦ Ω)
        have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ P) k
        let Psub := Measure.pi fun _ : {i : Fin n // i ≠ k} ↦ P
        let T : Set (Ω × ({i : Fin n // i ≠ k} → Ω)) :=
          {p | ε / 2 ≤ |orderedUStatistic (g p.1) p.2 - μ p.1|}
        have hT_meas : MeasurableSet T := by
          have hU_m : Measurable
              (fun p : Ω × ({i : Fin n // i ≠ k} → Ω) ↦ orderedUStatistic (g p.1) p.2) := by
            rw [show (fun p : Ω × ({i : Fin n // i ≠ k} → Ω) ↦ orderedUStatistic (g p.1) p.2) =
                fun p ↦ ((Fintype.card (Fin d ↪ {i : Fin n // i ≠ k}) : ℝ)⁻¹) *
                  ∑ e : Fin d ↪ {i : Fin n // i ≠ k}, g p.1 (p.2 ∘ e) from
              funext fun p ↦ by rw [orderedUStatistic_def, smul_eq_mul]]
            exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
              hg_meas.comp (measurable_fst.prodMk
                (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e i)).comp measurable_snd)))
          have hμ_m : Measurable (fun p : Ω × ({i : Fin n // i ≠ k} → Ω) ↦ μ p.1) :=
            (hg_meas.stronglyMeasurable.integral_prod_right' (ν := πd)).measurable.comp
              measurable_fst
          exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hU_m.sub hμ_m))
        have hpre : sp ⁻¹' T =
            {z : Fin n → Ω |
              ε / 2 ≤ |orderedUStatistic (g (z k)) (fun i : {i : Fin n // i ≠ k} ↦ z i) -
                μ (z k)|} := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, sp, Equiv.piSplitAt]
          rfl
        have hmeas_eq : Pn (sp ⁻¹' T) = (P.prod Psub) T :=
          hmp.measure_preimage hT_meas.nullMeasurableSet
        have hprod_le : (P.prod Psub) T ≤ ENNReal.ofReal (C4 / (m : ℝ) ^ 2) := by
          rw [Measure.prod_apply hT_meas]
          have hsec : ∀ ω : Ω, Psub {z' | (ω, z') ∈ T} ≤ ENNReal.ofReal (C4 / (m : ℝ) ^ 2) := by
            intro ω
            have hcard_eq : Fintype.card {i : Fin n // i ≠ k} = m := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            let eqv : Fin m ≃ {i : Fin n // i ≠ k} := (Fintype.equivFinOfCardEq hcard_eq).symm
            let e : (Fin m → Ω) ≃ᵐ ({i : Fin n // i ≠ k} → Ω) :=
              MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ≠ k} ↦ Ω) eqv
            have hmp_sub := measurePreserving_piCongrLeft (fun _ : {i : Fin n // i ≠ k} ↦ P) eqv
            let S' : Set (Fin m → Ω) :=
              {z' : Fin m → Ω | ε / 2 ≤ |orderedUStatistic (g ω) z' - μ ω|}
            have hpre' : e ⁻¹' {z' : {i : Fin n // i ≠ k} → Ω | (ω, z') ∈ T} = S' := by
              ext z'
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, S']
              have hord_eq : orderedUStatistic (g ω) (e z') = orderedUStatistic (g ω) z' := by
                let φ : (Fin d ↪ Fin m) ≃ (Fin d ↪ {i : Fin n // i ≠ k}) :=
                  { toFun := fun f ↦ f.trans eqv.toEmbedding
                    invFun := fun f ↦ f.trans eqv.symm.toEmbedding
                    left_inv := fun f ↦ DFunLike.ext _ _ fun i ↦ by simp
                    right_inv := fun f ↦ DFunLike.ext _ _ fun i ↦ by simp }
                rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul,
                  Fintype.card_congr φ]
                congr 1
                refine (Fintype.sum_equiv φ _ _ fun f ↦ ?_).symm
                congr 1; ext i
                simp [φ, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
              rw [hord_eq]
            have hmem_sec : MeasurableSet {z' : {i : Fin n // i ≠ k} → Ω | (ω, z') ∈ T} :=
              hT_meas.preimage (measurable_const.prodMk measurable_id)
            have heq_m : Psub {z' | (ω, z') ∈ T} = (Measure.pi fun _ : Fin m ↦ P) S' := by
              rw [← hpre', hmp_sub.measure_preimage hmem_sec.nullMeasurableSet]
            rw [heq_m, ← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal (hbound m hdm ω)
          calc ∫⁻ ω : Ω, Psub {z' | (ω, z') ∈ T} ∂P
              ≤ ∫⁻ _ : Ω, ENNReal.ofReal (C4 / (m : ℝ) ^ 2) ∂P :=
                lintegral_mono hsec
            _ = ENNReal.ofReal (C4 / (m : ℝ) ^ 2) := by simp
        have hm_real : (m : ℝ) = (n : ℝ) - 1 := by
          dsimp only [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
        calc Pn.real {z : Fin n → Ω |
                ε ≤ |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) - μ (z k)|}
            ≤ Pn.real (sp ⁻¹' T) := measureReal_mono (hpre ▸ hsub_k) (measure_ne_top _ _)
          _ = ((P.prod Psub) T).toReal := by rw [measureReal_def, hmeas_eq]
          _ ≤ (ENNReal.ofReal (C4 / (m : ℝ) ^ 2)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
          _ = C4 / ((n : ℝ) - 1) ^ 2 := by
              rw [ENNReal.toReal_ofReal (by positivity), hm_real]
      rw [show {z : Fin n → Ω | ∃ k : Fin n,
            ε ≤ |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) - μ (z k)|} =
          ⋃ k : Fin n, {z : Fin n → Ω |
            ε ≤ |(n : ℝ)⁻¹ ^ d * ∑ e : Fin d → Fin n, g (z k) (z ∘ e) - μ (z k)|} by
        ext z; simp]
      exact ((measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun k _ ↦ hcoord k)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    · have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) * (1 / ((n : ℝ) - 1))) =ᶠ[atTop]
            fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hn1 : ((n : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
          field_simp [hn1]
        refine Tendsto.congr' heq ?_
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
          have heq1 : (fun n : ℕ ↦ (1 - 1 / (n : ℝ))⁻¹) =ᶠ[atTop]
              fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1) := by
            filter_upwards [eventually_ge_atTop 2] with n hn
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hn1 : ((n : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
            field_simp [hn0, hn1]
          refine Tendsto.congr' heq1 ?_
          simpa using
            (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) |>.inv₀ (by norm_num)
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
        simpa only [one_mul] using h1.mul h2
      have hmul : Tendsto (fun n : ℕ ↦ C4 * ((n : ℝ) / ((n : ℝ) - 1) ^ 2)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hratio.const_mul C4
      exact hmul.congr fun n ↦ by ring

end UStatisticConcentration

end ProbabilityTheory
