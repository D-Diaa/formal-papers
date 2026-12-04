module

public import PaperLib.Probability.StochasticProcess.ShiftedSewing.Core
public import PaperLib.Probability.StochasticProcess.ShiftedSewing.Dyadic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Shifted Stochastic Sewing Lemma

This module establishes the shifted stochastic sewing lemma (Lê 2020; Matsuda–Perkowski 2022)
and its vanishing-mesh Riemann-sum convergence bounds for real-valued two-parameter adapted
processes on $[0, T]$ in $L^p(P)$ for all real exponents $p \ge 2$:

* **Explicit universal constants** (in
  `PaperLib.Probability.StochasticProcess.ShiftedSewing.Core`):
  `ProbabilityTheory.shiftedSewingExponent` ($\delta > 0$),
  `ProbabilityTheory.shiftedSewingConst₁` ($C_1 > 0$),
  `ProbabilityTheory.shiftedSewingConst₂` ($C_2 > 0$), and
  `ProbabilityTheory.shiftedSewingPartitionConst` ($C_3 > 0$).
* **Existence and uniqueness**: `ProbabilityTheory.shiftedStochasticSewing` and
  `ProbabilityTheory.shiftedStochasticSewing_unique` construct the sewn process $\mathcal{A}$ on
  $[0, T]$ (unique up to modification) via discrete Burkholder–Davis–Gundy martingale-difference
  estimates, dyadic lag telescoping, strong induction over uniform grids, and dyadic $L^p$
  limits (without assuming continuity of the germ $A$).
* **Arbitrary-partition and zero-limit Riemann-sum bounds**:
  `ProbabilityTheory.eLpNorm_sub_partitionSum_le_of_shiftedSewing` bounds
  $\|\mathcal{A}_T - \sum_i A_{\pi_i, \pi_{i+1}}\|_{L^p} \le C_3 (\Gamma_1 + \Gamma_2) h^\delta$
  for every finite partition $\pi$ of $[0, T]$ of mesh at most $h$ via a dyadic length-class
  decomposition, while `ProbabilityTheory.ae_eq_zero_of_shiftedSewing_direct`,
  `ProbabilityTheory.eLpNorm_partitionSum_le_of_shiftedSewing`, and
  `ProbabilityTheory.eLpNorm_uniformPartitionSum_le_of_shiftedSewing` specialize to direct germ
  bounds where $\mathcal{A}_t = 0$ almost surely.
* **Nontrivial witnesses**: `ProbabilityTheory.exists_nontrivial_shiftedStochasticSewing_witness`
  (discontinuous jump-martingale germ on the fair-coin space `Bool`) and
  `ProbabilityTheory.exists_nontrivial_zeroLimit_shiftedSewing_witness` (nonzero random germ with
  vanishing sewn limit on `Bool`).

## Main declarations

* `ProbabilityTheory.shiftedStochasticSewing_unique`, `ProbabilityTheory.shiftedStochasticSewing`.
* `ProbabilityTheory.eLpNorm_sub_partitionSum_le_of_shiftedSewing`.
* `ProbabilityTheory.ae_eq_zero_of_shiftedSewing_direct`,
  `ProbabilityTheory.eLpNorm_partitionSum_le_of_shiftedSewing`,
  `ProbabilityTheory.eLpNorm_uniformPartitionSum_le_of_shiftedSewing`.
* `ProbabilityTheory.exists_nontrivial_shiftedStochasticSewing_witness`,
  `ProbabilityTheory.exists_nontrivial_zeroLimit_shiftedSewing_witness`.
-/

public section

open Filter Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Dyadic length-class partition bounds and main theorems -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma eLpNorm_finsetSum_le {ι : Type*} {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p P ≤ ∑ i ∈ s, eLpNorm (f i) p P := by
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i by ext ω; simp]; exact eLpNorm_sum_le hp

private lemma eLpNorm_partitionSum_le_of_germ_bounds {ℱ : Filtration ℝ mΩ}
    {R : ℝ → ℝ → Ω → ℝ} {T' p α β₁ β₂ M K₁ K₂ K₃ : ℝ} (hT' : 0 < T') (hp : 2 ≤ p)
    (hα : 0 ≤ α) (hM : 0 < M) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (hR_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T' → StronglyMeasurable[ℱ t] (R s t))
    (hR_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T' → MemLp (R s t) (ENNReal.ofReal p) P)
    (hR₁ : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T' →
      eLpNorm (R s t) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₁ * (t - s) ^ β₁ + K₂ * (t - s) ^ (β₂ - α)))
    (hR₂ : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T' → M * (t - s) ≤ s - v →
      eLpNorm (P[R s t | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₃ * (s - v) ^ (-α) * (t - s) ^ β₂))
    {n : ℕ} {π : Fin (n + 1) → ℝ} (hπ_mono : StrictMono π) (hπ0 : π 0 = 0)
    (hπT : π (Fin.last n) = T') {h : ℝ} (hh : 0 < h)
    (hmesh : ∀ i : Fin n, π i.succ - π i.castSucc ≤ h) :
    let η := sewingSlack α β₂; let γ := max (1 / 2 - α) 0 + η
    let δ := shiftedSewingExponent α β₁ β₂
    eLpNorm (fun ω ↦ ∑ i : Fin n, R (π i.castSucc) (π i.succ) ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (((sewingCB1 p M * Real.sqrt (2 * T') *
          (K₁ * T' ^ (β₁ - 1 / 2 - δ) + K₂ * T' ^ (β₂ - α - 1 / 2 - δ)) +
        sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ * T' ^ (β₂ - α - (1 / 2 + γ) - δ)) /
        (1 - (2 : ℝ) ^ (-δ))) * h ^ δ) := by
  intro η γ δ
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hη0, hη1, hCB1, hCB2, hexp_gap⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  have hδ_pos := shiftedSewingExponent_pos hβ₁ hβα hβ₂
  have hδ_β₁ : δ ≤ β₁ - 1 / 2 := by
    dsimp only [δ]; rw [shiftedSewingExponent_def]; exact min_le_left _ _
  have hδ_η : δ ≤ η := by
    dsimp only [δ, η]; rw [shiftedSewingExponent_def, sewingSlack_def]; exact min_le_right _ _
  have hδ_βα : δ ≤ β₂ - α - 1 / 2 := hδ_η.trans <| by
    dsimp only [η]; rw [sewingSlack_def]
    exact (min_le_left _ _).trans (by linarith [min_le_right (β₂ - 1) (β₂ - α - 1 / 2)])
  set h' := min h T'; have hh' : 0 < h' := lt_min hh hT'
  have hh'_leT : h' ≤ T' := min_le_right _ _
  have hπ_nn : ∀ k : Fin (n + 1), 0 ≤ π k := fun k ↦ hπ0 ▸ hπ_mono.monotone (Fin.zero_le k)
  have hπ_leT : ∀ k : Fin (n + 1), π k ≤ T' := fun k ↦ hπT ▸ hπ_mono.monotone (Fin.le_last k)
  have hΔ_pos : ∀ i : Fin n, 0 < π i.succ - π i.castSucc := fun i ↦
    sub_pos.mpr (hπ_mono (Fin.castSucc_lt_succ (i := i)))
  have hΔ_le : ∀ i : Fin n, π i.succ - π i.castSucc ≤ h' := fun i ↦
    le_min (hmesh i) (by linarith [hπ_nn i.castSucc, hπ_leT i.succ])
  have hex_cls : ∀ i : Fin n, ∃ m : ℕ, h' / (2 : ℝ) ^ (m + 1) < π i.succ - π i.castSucc :=
    fun i ↦ by
      have htend : Tendsto (fun m : ℕ ↦ h' / (2 : ℝ) ^ (m + 1)) atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ h' * ((2 : ℝ)⁻¹) ^ (m + 1)) atTop (nhds 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)).const_mul h'
        exact h1.congr fun m ↦ by rw [div_eq_mul_inv, inv_pow]
      exact (htend.eventually (gt_mem_nhds (hΔ_pos i))).exists
  classical
  let cls : Fin n → ℕ := fun i ↦ Nat.find (hex_cls i)
  have hcls_lo : ∀ i : Fin n, h' / (2 : ℝ) ^ (cls i + 1) < π i.succ - π i.castSucc :=
    fun i ↦ Nat.find_spec (hex_cls i)
  have hcls_hi : ∀ i : Fin n, π i.succ - π i.castSucc ≤ h' / (2 : ℝ) ^ (cls i) := fun i ↦ by
    rcases Nat.eq_zero_or_pos (cls i) with h0 | hpos
    · rw [h0, pow_zero, div_one]; exact hΔ_le i
    · have hmin := not_lt.mp (Nat.find_min (hex_cls i) (Nat.sub_lt hpos Nat.one_pos))
      rwa [Nat.sub_add_cancel hpos] at hmin
  let M_set : Finset ℕ := Finset.univ.image cls
  let M_max : ℕ := M_set.sup id + 1
  have hclass : ∀ m ∈ M_set,
      eLpNorm (fun ω ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ cls i = m),
          R (π i.castSucc) (π i.succ) ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((sewingCB1 p M * Real.sqrt (2 * T') *
            (K₁ * T' ^ (β₁ - 1 / 2 - δ) + K₂ * T' ^ (β₂ - α - 1 / 2 - δ)) +
          sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ *
            T' ^ (β₂ - α - (1 / 2 + γ) - δ)) * (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m)) := fun m _ ↦ by
    let Sm := Finset.univ.filter (fun i : Fin n ↦ cls i = m)
    set q := Sm.card; let e : Fin q ↪o Fin n := Sm.orderEmbOfFin rfl
    set hm := h' / (2 : ℝ) ^ m; have hhm : 0 < hm := by positivity
    have hhm_leT : hm ≤ T' :=
      (div_le_self hh'.le (by exact_mod_cast Nat.one_le_two_pow)).trans hh'_leT
    let a : ℕ → ℝ := fun k ↦ if hk : k < q then π (e ⟨k, hk⟩).castSucc else 0
    let b : ℕ → ℝ := fun k ↦ if hk : k < q then π (e ⟨k, hk⟩).succ else 0
    let Z : ℕ → Ω → ℝ := fun k ↦
      if hk : k < q then R (π (e ⟨k, hk⟩).castSucc) (π (e ⟨k, hk⟩).succ) else 0
    have hmem_e : ∀ k (hk : k < q), cls (e ⟨k, hk⟩) = m := fun k hk ↦
      (Finset.mem_filter.mp (Sm.orderEmbOfFin_mem rfl ⟨k, hk⟩)).2
    have hsum_eq : (fun ω ↦ ∑ i ∈ Sm, R (π i.castSucc) (π i.succ) ω) =
        fun ω ↦ ∑ k ∈ Finset.range q, Z k ω := by
      ext ω
      calc ∑ i ∈ Sm, R (π i.castSucc) (π i.succ) ω
          = ∑ k : Fin q, R (π (e k).castSucc) (π (e k).succ) ω := by
              rw [← Finset.sum_coe_sort Sm]
              refine (Fintype.sum_equiv (Sm.orderIsoOfFin rfl).toEquiv
                (fun k ↦ R (π (e k).castSucc) (π (e k).succ) ω)
                (fun i ↦ R (π i.1.castSucc) (π i.1.succ) ω) fun k ↦ ?_).symm
              rfl
        _ = ∑ k ∈ Finset.range q, Z k ω := by
              rw [Finset.sum_fin_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              by_cases hk : k < q <;> simp [Z, hk]
    have hq_le : (q : ℝ) ≤ 2 * T' / hm := by
      rw [le_div_iff₀ hhm]
      have h1 : (q : ℝ) * (hm / 2) ≤ ∑ i ∈ Sm, (π i.succ - π i.castSucc) := by
        calc (q : ℝ) * (hm / 2) = ∑ _i ∈ Sm, (hm / 2) := by simp [q]
          _ ≤ ∑ i ∈ Sm, (π i.succ - π i.castSucc) := Finset.sum_le_sum fun i hi ↦ by
              have hci := (Finset.mem_filter.mp hi).2
              have hlo := hcls_lo i; rw [hci, pow_succ, ← div_div] at hlo; exact hlo.le
      have h2 : ∑ i ∈ Sm, (π i.succ - π i.castSucc) ≤ T' :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ ↦ (hΔ_pos i).le).trans (by rw [sum_fin_telesc, hπT, hπ0, sub_zero])
      linarith
    rw [hsum_eq]
    have hsh := eLpNorm_sum_le_of_shifted_bounds (ℱ := ℱ) (P := P) (a := a) (b := b) (Z := Z)
      (N := q) (η := η) (h := hm) (B₁ := K₁ * hm ^ β₁ + K₂ * hm ^ (β₂ - α)) (B₂ := K₃ * hm ^ β₂)
      hp hα hM hη0 hη1 hhm (by positivity) (by positivity)
      (fun hq ↦ by simp [a, hq, hπ_nn])
      (fun k hk ↦ by
        simp only [a, b, hk, ↓reduceDIte]
        have hlo := hcls_lo (e ⟨k, hk⟩); rw [hmem_e k hk, pow_succ, ← div_div] at hlo; linarith)
      (fun k hk ↦ by
        simp only [a, b, hk, ↓reduceDIte]
        have hhi := hcls_hi (e ⟨k, hk⟩); rwa [hmem_e k hk] at hhi)
      (fun k hk ↦ by
        have hk1 : k < q := Nat.lt_of_succ_lt hk
        simp only [a, b, hk, hk1, ↓reduceDIte]
        have hlt : e ⟨k, hk1⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by simp [Fin.lt_def])
        exact hπ_mono.monotone (show (e ⟨k, hk1⟩).succ ≤ (e ⟨k + 1, hk⟩).castSucc from
          Nat.succ_le_of_lt hlt))
      (fun k hk ↦ by
        simp only [Z, hk, ↓reduceDIte]
        have hbk : b k = π (e ⟨k, hk⟩).succ := by dsimp only [b]; simp only [hk, ↓reduceDIte]
        rw [hbk]
        exact hR_sm (hπ_nn _) (hπ_mono (Fin.castSucc_lt_succ (i := e ⟨k, hk⟩))) (hπ_leT _))
      (fun k hk ↦ by
        simp only [Z, hk, ↓reduceDIte]
        exact hR_Lp (hπ_nn _) (hπ_mono (Fin.castSucc_lt_succ (i := e ⟨k, hk⟩))) (hπ_leT _))
      (fun k hk ↦ by
        simp only [Z, hk, ↓reduceDIte]
        have hhi := hcls_hi (e ⟨k, hk⟩); rw [hmem_e k hk] at hhi
        refine (hR₁ (hπ_nn _) (hπ_mono (Fin.castSucc_lt_succ (i := e ⟨k, hk⟩))) (hπ_leT _)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hb1 := Real.rpow_le_rpow (hΔ_pos _).le hhi (by linarith : 0 ≤ β₁)
        have hb2 := Real.rpow_le_rpow (hΔ_pos _).le hhi (by linarith : 0 ≤ β₂ - α)
        gcongr)
      (fun k hk v hv hva hshv ↦ by
        simp only [a, b, Z, hk, ↓reduceDIte] at hva hshv ⊢
        have hhi := hcls_hi (e ⟨k, hk⟩); rw [hmem_e k hk] at hhi
        refine (hR₂ hv hva (hπ_mono (Fin.castSucc_lt_succ (i := e ⟨k, hk⟩)))
          (hπ_leT _) hshv).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc, mul_comm ((π (e ⟨k, hk⟩).castSucc - v) ^ (-α)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hΔ_pos _).le hhi (by linarith : 0 ≤ β₂)) hK₃) (by positivity))
    refine hsh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hhm_pow : ∀ d : ℝ, δ ≤ d → hm ^ d ≤ T' ^ (d - δ) * (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m) :=
      fun d hd ↦ by
        have h1 : hm ^ d = hm ^ (d - δ) * hm ^ δ := by
          rw [← Real.rpow_add hhm]; congr 1; ring
        have h2 : hm ^ (d - δ) ≤ T' ^ (d - δ) :=
          Real.rpow_le_rpow hhm.le hhm_leT (sub_nonneg.mpr hd)
        have h3 : hm ^ δ = h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m := by
          dsimp only [hm]; rw [div_eq_mul_inv, Real.mul_rpow hh'.le (by positivity),
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) m,
            ← Real.rpow_mul zero_le_two]; congr 2; ring
        have h3_nn : 0 ≤ h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m := by positivity
        rw [h1, h3]; gcongr
    have hq12 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * T') * hm ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * T' / hm) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (by positivity)
        _ = (2 * T') ^ (1 / 2 : ℝ) * hm ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow hhm.le, Real.rpow_neg hhm.le]
    have hqg : (q : ℝ) ^ (1 / 2 + γ) ≤ (2 * T') ^ (1 / 2 + γ) * hm ^ (-(1 / 2 + γ)) := by
      calc (q : ℝ) ^ (1 / 2 + γ) ≤ (2 * T' / hm) ^ (1 / 2 + γ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (by positivity)
        _ = (2 * T') ^ (1 / 2 + γ) * hm ^ (-(1 / 2 + γ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow hhm.le, Real.rpow_neg hhm.le]
    have ht1 : sewingCB1 p M * (q : ℝ) ^ (1 / 2 : ℝ) * (K₁ * hm ^ β₁ + K₂ * hm ^ (β₂ - α)) ≤
        sewingCB1 p M * Real.sqrt (2 * T') *
          (K₁ * T' ^ (β₁ - 1 / 2 - δ) + K₂ * T' ^ (β₂ - α - 1 / 2 - δ)) *
          (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m) := by
      have hpa : hm ^ (-(1 / 2 : ℝ)) * hm ^ β₁ = hm ^ (β₁ - 1 / 2) := by
        rw [← Real.rpow_add hhm]; congr 1; ring
      have hpb : hm ^ (-(1 / 2 : ℝ)) * hm ^ (β₂ - α) = hm ^ (β₂ - α - 1 / 2) := by
        rw [← Real.rpow_add hhm]; congr 1; ring
      calc _ ≤ sewingCB1 p M * (Real.sqrt (2 * T') * hm ^ (-(1 / 2 : ℝ))) *
              (K₁ * hm ^ β₁ + K₂ * hm ^ (β₂ - α)) := by gcongr
        _ = sewingCB1 p M * Real.sqrt (2 * T') * (K₁ * (hm ^ (-(1 / 2 : ℝ)) * hm ^ β₁) +
              K₂ * (hm ^ (-(1 / 2 : ℝ)) * hm ^ (β₂ - α))) := by ring
        _ = sewingCB1 p M * Real.sqrt (2 * T') *
              (K₁ * hm ^ (β₁ - 1 / 2) + K₂ * hm ^ (β₂ - α - 1 / 2)) := by rw [hpa, hpb]
        _ ≤ sewingCB1 p M * Real.sqrt (2 * T') *
              (K₁ * (T' ^ (β₁ - 1 / 2 - δ) * (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m)) +
               K₂ * (T' ^ (β₂ - α - 1 / 2 - δ) * (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m))) := by
              exact mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left (hhm_pow _ hδ_β₁) hK₁)
                  (mul_le_mul_of_nonneg_left (hhm_pow _ hδ_βα) hK₂)) (by positivity)
        _ = _ := by ring
    have ht2 : sewingCB2 p α M η * (q : ℝ) ^ (1 / 2 + γ) * hm ^ (-α) * (K₃ * hm ^ β₂) ≤
        sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ * T' ^ (β₂ - α - (1 / 2 + γ) - δ) *
          (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m) := by
      have hpc : hm ^ (-(1 / 2 + γ)) * hm ^ (-α) * hm ^ β₂ = hm ^ (β₂ - α - (1 / 2 + γ)) := by
        rw [← Real.rpow_add hhm, ← Real.rpow_add hhm]; congr 1; ring
      calc _ ≤ sewingCB2 p α M η * ((2 * T') ^ (1 / 2 + γ) * hm ^ (-(1 / 2 + γ))) *
              hm ^ (-α) * (K₃ * hm ^ β₂) := by gcongr
        _ = sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ *
              (hm ^ (-(1 / 2 + γ)) * hm ^ (-α) * hm ^ β₂) := by ring
        _ = sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ *
              hm ^ (β₂ - α - (1 / 2 + γ)) := by rw [hpc]
        _ ≤ sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ *
              (T' ^ (β₂ - α - (1 / 2 + γ) - δ) * (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m)) := by
            gcongr; exact hhm_pow _ (hδ_η.trans hexp_gap)
        _ = _ := by ring
    linarith
  have hfib : (fun ω ↦ ∑ i : Fin n, R (π i.castSucc) (π i.succ) ω) =
      fun ω ↦ ∑ m ∈ M_set, ∑ i ∈ Finset.univ.filter (fun i ↦ cls i = m),
        R (π i.castSucc) (π i.succ) ω := by
    ext ω; exact (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem cls
      (Finset.mem_univ i)) _).symm
  rw [hfib]
  refine ((eLpNorm_finsetSum_le hp_ge1).trans (Finset.sum_le_sum hclass)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show ∑ m ∈ M_set, (sewingCB1 p M * Real.sqrt (2 * T') * (K₁ * T' ^ (β₁ - 1 / 2 - δ) +
        K₂ * T' ^ (β₂ - α - 1 / 2 - δ)) + sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ *
        T' ^ (β₂ - α - (1 / 2 + γ) - δ)) * (h' ^ δ * ((2 : ℝ) ^ (-δ)) ^ m) =
      (sewingCB1 p M * Real.sqrt (2 * T') * (K₁ * T' ^ (β₁ - 1 / 2 - δ) +
        K₂ * T' ^ (β₂ - α - 1 / 2 - δ)) + sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ *
        T' ^ (β₂ - α - (1 / 2 + γ) - δ)) * h' ^ δ * ∑ m ∈ M_set, ((2 : ℝ) ^ (-δ)) ^ m by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
  have hsub : M_set ⊆ Finset.range M_max := fun m hm ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  have hgeom : ∑ m ∈ M_set, ((2 : ℝ) ^ (-δ)) ^ m ≤ 1 / (1 - (2 : ℝ) ^ (-δ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_geom_two_neg_rpow_le hδ_pos M_max)
  have hh'δ : h' ^ δ ≤ h ^ δ := Real.rpow_le_rpow hh'.le (min_le_left h T') hδ_pos.le
  have h1δ := one_sub_two_neg_pos hδ_pos
  have hsum_nn : 0 ≤ ∑ m ∈ M_set, ((2 : ℝ) ^ (-δ)) ^ m := Finset.sum_nonneg fun _ _ ↦ by positivity
  calc _ ≤ (sewingCB1 p M * Real.sqrt (2 * T') * (K₁ * T' ^ (β₁ - 1 / 2 - δ) +
          K₂ * T' ^ (β₂ - α - 1 / 2 - δ)) + sewingCB2 p α M η * (2 * T') ^ (1 / 2 + γ) * K₃ *
          T' ^ (β₂ - α - (1 / 2 + γ) - δ)) * h ^ δ * (1 / (1 - (2 : ℝ) ^ (-δ))) := by gcongr
    _ = _ := by ring

/-- **Uniqueness up to modification** in the shifted stochastic sewing lemma: any two adapted
$L^p$ processes vanishing a.e. at $0$ that satisfy the shifted sewing increment bounds with respect
to the same germ $A$ (for any nonnegative constants $K_1, K_2, K_3$) agree $P$-a.e. at every
$t \in [0, T]$. -/
theorem shiftedStochasticSewing_unique {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {𝒜 𝒜' : ℝ → Ω → ℝ} {T p α β₁ β₂ M K₁ K₂ K₃ K₁' K₂' K₃' : ℝ}
    (hp : 2 ≤ p) (hα : 0 ≤ α) (hM : 0 < M)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hK₁' : 0 ≤ K₁') (hK₂' : 0 ≤ K₂') (hK₃' : 0 ≤ K₃')
    (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (h0 : 𝒜 0 =ᵐ[P] 0) (h0' : 𝒜' 0 =ᵐ[P] 0)
    (hreg : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜 t) ∧ MemLp (𝒜 t) (ENNReal.ofReal p) P)
    (hreg' : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜' t) ∧ MemLp (𝒜' t) (ENNReal.ofReal p) P)
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (h1 : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
      eLpNorm (fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₁ * (t - s) ^ β₁ + K₂ * (t - s) ^ (β₂ - α)))
    (h2 : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₃ * (s - v) ^ (-α) * (t - s) ^ β₂))
    (h1' : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
      eLpNorm (fun ω ↦ 𝒜' t ω - 𝒜' s ω - A s t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₁' * (t - s) ^ β₁ + K₂' * (t - s) ^ (β₂ - α)))
    (h2' : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[fun ω ↦ 𝒜' t ω - 𝒜' s ω - A s t ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₃' * (s - v) ^ (-α) * (t - s) ^ β₂)) :
    ∀ t ∈ Icc 0 T, 𝒜 t =ᵐ[P] 𝒜' t := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact h0.trans h0'.symm
  let D : ℝ → Ω → ℝ := fun u ω ↦ 𝒜 u ω - 𝒜' u ω
  let R : ℝ → ℝ → Ω → ℝ := fun u v ω ↦ D v ω - D u ω
  have hR_sm : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ t → StronglyMeasurable[ℱ v] (R u v) :=
    fun u v hu huv hv ↦ by
      have huT : u ∈ Icc 0 T := ⟨hu, huv.le.trans (hv.trans ht.2)⟩
      have hvT : v ∈ Icc 0 T := ⟨hu.trans huv.le, hv.trans ht.2⟩
      exact ((hreg v hvT).1.sub (hreg' v hvT).1).sub
        (((hreg u huT).1.sub (hreg' u huT).1).mono (ℱ.mono huv.le))
  have hR_Lp : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ t → MemLp (R u v) (ENNReal.ofReal p) P :=
    fun u v hu huv hv ↦ by
      have huT : u ∈ Icc 0 T := ⟨hu, huv.le.trans (hv.trans ht.2)⟩
      have hvT : v ∈ Icc 0 T := ⟨hu.trans huv.le, hv.trans ht.2⟩
      exact ((hreg v hvT).2.sub (hreg' v hvT).2).sub ((hreg u huT).2.sub (hreg' u huT).2)
  have hR₁ : ∀ ⦃u v⦄, 0 ≤ u → u < v → v ≤ t → eLpNorm (R u v) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((K₁ + K₁') * (v - u) ^ β₁ + (K₂ + K₂') * (v - u) ^ (β₂ - α)) :=
    fun u v hu huv hv ↦ by
      rw [show R u v = (fun ω ↦ 𝒜 v ω - 𝒜 u ω - A u v ω) - fun ω ↦ 𝒜' v ω - 𝒜' u ω - A u v ω by
        ext ω; simp only [R, D, Pi.sub_apply]; ring]
      refine ((eLpNorm_sub_le hp_ge1).trans (add_le_add (h1 hu huv (hv.trans ht.2))
        (h1' hu huv (hv.trans ht.2)))).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hR₂ : ∀ ⦃w u v⦄, 0 ≤ w → w < u → u < v → v ≤ t → M * (v - u) ≤ u - w →
      eLpNorm (P[R u v | ℱ w]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((K₃ + K₃') * (u - w) ^ (-α) * (v - u) ^ β₂) :=
    fun w u v hw hwu huv hv hsh ↦ by
      have huT : u ∈ Icc 0 T := ⟨hw.trans hwu.le, huv.le.trans (hv.trans ht.2)⟩
      have hvT : v ∈ Icc 0 T := ⟨hw.trans (hwu.le.trans huv.le), hv.trans ht.2⟩
      have ha1 := (((hreg v hvT).2.sub (hreg u huT).2).sub
        (hA_Lp huT.1 huv hvT.2)).integrable hp_ge1
      have ha2 := (((hreg' v hvT).2.sub (hreg' u huT).2).sub
        (hA_Lp huT.1 huv hvT.2)).integrable hp_ge1
      have hce_eq : P[R u v | ℱ w] =ᵐ[P] P[fun ω ↦ 𝒜 v ω - 𝒜 u ω - A u v ω | ℱ w] -
          P[fun ω ↦ 𝒜' v ω - 𝒜' u ω - A u v ω | ℱ w] := by
        rw [show R u v = (fun ω ↦ 𝒜 v ω - 𝒜 u ω - A u v ω) - fun ω ↦ 𝒜' v ω - 𝒜' u ω - A u v ω by
          ext ω; simp only [R, D, Pi.sub_apply]; ring]
        exact condExp_sub ha1 ha2 (ℱ w)
      rw [eLpNorm_congr_ae hce_eq]
      refine ((eLpNorm_sub_le hp_ge1).trans (add_le_add (h2 hw hwu huv (hv.trans ht.2) hsh)
        (h2' hw hwu huv (hv.trans ht.2) hsh))).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hzero : eLpNorm (D t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal 0 := by
    have hδ := shiftedSewingExponent_pos hβ₁ hβα hβ₂
    obtain ⟨_, _, hCB1, hCB2, _⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
    have h1δ := one_sub_two_neg_pos hδ
    set η := sewingSlack α β₂; set γ := max (1 / 2 - α) 0 + η
    set δ := shiftedSewingExponent α β₁ β₂
    set C := (sewingCB1 p M * Real.sqrt (2 * t) * ((K₁ + K₁') * t ^ (β₁ - 1 / 2 - δ) +
        (K₂ + K₂') * t ^ (β₂ - α - 1 / 2 - δ)) + sewingCB2 p α M η * (2 * t) ^ (1 / 2 + γ) *
        (K₃ + K₃') * t ^ (β₂ - α - (1 / 2 + γ) - δ)) / (1 - (2 : ℝ) ^ (-δ))
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have hε : Tendsto (fun m : ℕ ↦ C * (t / ((m + 1 : ℕ) : ℝ)) ^ δ) atTop (nhds 0) := by
      have hdiv : Tendsto (fun m : ℕ ↦ t / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
      have := (Real.continuousAt_rpow_const (0 : ℝ) _ (Or.inr hδ.le)).tendsto.comp hdiv
      rw [Real.zero_rpow hδ.ne'] at this; simpa using this.const_mul C
    refine eLpNorm_le_of_tendsto_zero (f := fun _ ↦ D t) (by linarith) le_rfl
      (fun _ ↦ by positivity) (fun _ ↦ (hreg t ht).2.sub (hreg' t ht).2)
      ((hreg t ht).2.sub (hreg' t ht).2) hε (by simp) (Filter.Eventually.of_forall fun m ↦ ?_)
    let π : Fin ((m + 1) + 1) → ℝ := fun k ↦ (k.1 : ℝ) * t / ((m + 1 : ℕ) : ℝ)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h0eq : π 0 = 0 := by simp [π]
    have hTeq : π (Fin.last (m + 1)) = t := by
      dsimp only [π]; rw [Fin.val_last]; exact mul_div_cancel_left₀ t hm1_ne
    have hD_ae : D t =ᵐ[P] fun ω ↦ ∑ i : Fin (m + 1), R (π i.castSucc) (π i.succ) ω := by
      filter_upwards [h0, h0'] with ω hω hω'
      have htel := sum_fin_telesc (fun k : Fin ((m + 1) + 1) ↦ D (π k) ω)
      rw [h0eq, hTeq] at htel
      have hD0 : D 0 ω = 0 := by simp [D, show 𝒜 0 ω = 0 from hω, show 𝒜' 0 ω = 0 from hω']
      dsimp only [R]; linarith
    rw [zero_add, eLpNorm_congr_ae hD_ae]
    exact eLpNorm_partitionSum_le_of_germ_bounds (n := m + 1) (π := π) (h := t / ((m + 1 : ℕ) : ℝ))
      ht_pos hp hα hM (add_nonneg hK₁ hK₁') (add_nonneg hK₂ hK₂') (add_nonneg hK₃ hK₃') hβ₁ hβα hβ₂
      hR_sm hR_Lp hR₁ hR₂
      (fun i j hij ↦ div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) ht_pos) (by positivity))
      h0eq hTeq (by positivity) fun i ↦ le_of_eq (by
        dsimp only [π]; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring)
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))] at hzero
  filter_upwards [hzero] with ω hω; exact sub_eq_zero.mp hω

/-- **Shifted Stochastic Sewing Lemma** (Matsuda–Perkowski): given a two-parameter adapted
$L^p$ process $A$ on $[0, T]$ ($p \ge 2$) whose three-point coboundary satisfies the unconditional
bound with exponent $\beta_1 > 1/2$ and the shifted conditional expectation bound with parameters
$\alpha \ge 0$, $\beta_2 > 1$, $\beta_2 - \alpha > 1/2$, and shift $M > 0$, there exists an
adapted $L^p$ process $\mathcal{A}$ on $[0, T]$ with $\mathcal{A}_0 = 0$ (unique up to
modification) satisfying both shifted sewing increment estimates with explicit universal constants
`shiftedSewingConst₁ p α β₁ β₂ M` and `shiftedSewingConst₂ β₂`. -/
theorem shiftedStochasticSewing {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₁ β₂ M Γ₁ Γ₂ : ℝ} (hT : 0 < T) (hp : 2 ≤ p) (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂)
    (hM : 0 < M) (hα : 0 ≤ α) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → StronglyMeasurable[ℱ t] (A s t))
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (hδ₁ : ∀ ⦃s u t⦄, 0 ≤ s → s < u → u < t → t ≤ T →
      eLpNorm (fun ω ↦ A s t ω - A s u ω - A u t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₁ * (t - s) ^ β₁))
    (hδ₂ : ∀ ⦃v s u t⦄, 0 ≤ v → v < s → s < u → u < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[fun ω ↦ A s t ω - A s u ω - A u t ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂)) :
    ∃ 𝒜 : ℝ → Ω → ℝ, 𝒜 0 = 0 ∧
      (∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜 t) ∧ MemLp (𝒜 t) (ENNReal.ofReal p) P) ∧
      (∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
        eLpNorm (fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (shiftedSewingConst₁ p α β₁ β₂ M *
            (Γ₁ * (t - s) ^ β₁ + Γ₂ * (t - s) ^ (β₂ - α)))) ∧
      (∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
        eLpNorm (P[fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω | ℱ v]) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (shiftedSewingConst₂ β₂ * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂)) ∧
      (∀ 𝒜' : ℝ → Ω → ℝ, 𝒜' 0 =ᵐ[P] 0 →
        (∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜' t) ∧ MemLp (𝒜' t) (ENNReal.ofReal p) P) →
        (∃ K₁ K₂ K₃, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
          (∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
            eLpNorm (fun ω ↦ 𝒜' t ω - 𝒜' s ω - A s t ω) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (K₁ * (t - s) ^ β₁ + K₂ * (t - s) ^ (β₂ - α))) ∧
          (∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
            eLpNorm (P[fun ω ↦ 𝒜' t ω - 𝒜' s ω - A s t ω | ℱ v]) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (K₃ * (s - v) ^ (-α) * (t - s) ^ β₂))) →
        ∀ t ∈ Icc 0 T, 𝒜' t =ᵐ[P] 𝒜 t) := by
  obtain ⟨𝒜, h0, hreg, h1, h2⟩ := exists_shifted_sewing_process hT hp hα hM hΓ₁ hΓ₂ hβ₁ hβα hβ₂
    hA_sm hA_Lp hδ₁ hδ₂
  refine ⟨𝒜, h0, hreg, h1, h2, fun 𝒜' h0' hreg' ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, h1', h2'⟩ ↦ ?_⟩
  have hC₁ := (shiftedSewingConst₁_pos (p := p) (M := M) hβ₁ hβα hβ₂).le
  have hC₂ := (shiftedSewingConst₂_pos hβ₂).le
  exact shiftedStochasticSewing_unique hp hα hM hK₁ hK₂ hK₃ (mul_nonneg hC₁ hΓ₁)
    (mul_nonneg hC₁ hΓ₂) (mul_nonneg hC₂ hΓ₂) hβ₁ hβα hβ₂ h0' (by rw [h0]) hreg' hreg hA_Lp h1' h2'
    (fun s t hs hst ht ↦ (h1 hs hst ht).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
    (fun v s t hv hvs hst ht hsh ↦ (h2 hv hvs hst ht hsh).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))

/-- **Arbitrary-partition Riemann-sum convergence bound** for the shifted stochastic sewing lemma:
for any finite partition $\pi$ of $[0, T]$ with mesh at most $h > 0$,
$\|\mathcal{A}_T - \sum_i A_{\pi_i, \pi_{i+1}}\|_{L^p} \le C_3 (\Gamma_1 + \Gamma_2) h^\delta$. -/
theorem eLpNorm_sub_partitionSum_le_of_shiftedSewing {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {𝒜 : ℝ → Ω → ℝ} {T p α β₁ β₂ M Γ₁ Γ₂ : ℝ} (hT : 0 < T) (hp : 2 ≤ p) (hΓ₁ : 0 ≤ Γ₁)
    (hΓ₂ : 0 ≤ Γ₂) (hM : 0 < M) (hα : 0 ≤ α) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α))
    (hβ₂ : 1 < β₂) (h0 : 𝒜 0 =ᵐ[P] 0)
    (hreg : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜 t) ∧ MemLp (𝒜 t) (ENNReal.ofReal p) P)
    (hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → StronglyMeasurable[ℱ t] (A s t))
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (h1 : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
      eLpNorm (fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (shiftedSewingConst₁ p α β₁ β₂ M *
          (Γ₁ * (t - s) ^ β₁ + Γ₂ * (t - s) ^ (β₂ - α))))
    (h2 : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (shiftedSewingConst₂ β₂ * Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂))
    {n : ℕ} {π : Fin (n + 1) → ℝ} (hπ_mono : StrictMono π) (hπ0 : π 0 = 0)
    (hπT : π (Fin.last n) = T) {h : ℝ} (hh : 0 < h)
    (hmesh : ∀ i : Fin n, π i.succ - π i.castSucc ≤ h) :
    eLpNorm (fun ω ↦ 𝒜 T ω - ∑ i : Fin n, A (π i.castSucc) (π i.succ) ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (shiftedSewingPartitionConst p α β₁ β₂ M T * (Γ₁ + Γ₂) *
        h ^ shiftedSewingExponent α β₁ β₂) := by
  have hC₁ := (shiftedSewingConst₁_pos (p := p) (M := M) hβ₁ hβα hβ₂).le
  have hC₂ := (shiftedSewingConst₂_pos hβ₂).le
  have hae : (fun ω ↦ 𝒜 T ω - ∑ i : Fin n, A (π i.castSucc) (π i.succ) ω) =ᵐ[P]
      fun ω ↦ ∑ i : Fin n,
        (𝒜 (π i.succ) ω - 𝒜 (π i.castSucc) ω - A (π i.castSucc) (π i.succ) ω) := by
    filter_upwards [h0] with ω hω
    have htel := sum_fin_telesc (fun k : Fin (n + 1) ↦ 𝒜 (π k) ω)
    rw [hπ0, hπT, show 𝒜 0 ω = 0 from hω, sub_zero] at htel
    rw [Finset.sum_sub_distrib, htel]
  rw [eLpNorm_congr_ae hae]
  have hbd := eLpNorm_partitionSum_le_of_germ_bounds hT hp hα hM (mul_nonneg hC₁ hΓ₁)
    (mul_nonneg hC₁ hΓ₂) (mul_nonneg hC₂ hΓ₂) hβ₁ hβα hβ₂
    (fun s t hs hst ht ↦ ((hreg t ⟨hs.trans hst.le, ht⟩).1.sub
      ((hreg s ⟨hs, hst.le.trans ht⟩).1.mono (ℱ.mono hst.le))).sub (hA_sm hs hst ht))
    (fun s t hs hst ht ↦ ((hreg t ⟨hs.trans hst.le, ht⟩).2.sub
      (hreg s ⟨hs, hst.le.trans ht⟩).2).sub (hA_Lp hs hst ht))
    (fun s t hs hst ht ↦ (h1 hs hst ht).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
    (fun v s t hv hvs hst ht hsh ↦ (h2 hv hvs hst ht hsh).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
    hπ_mono hπ0 hπT hh hmesh
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨_, _, hCB1, hCB2, _⟩ := sewing_aux_pos (p := p) (M := M) hβα hβ₂
  have hδ := shiftedSewingExponent_pos hβ₁ hβα hβ₂
  have h1δ := one_sub_two_neg_pos hδ
  set η := sewingSlack α β₂; set γ := max (1 / 2 - α) 0 + η
  set δ := shiftedSewingExponent α β₁ β₂
  rw [shiftedSewingPartitionConst_eq]
  have hnum : sewingCB1 p M * Real.sqrt (2 * T) *
        (shiftedSewingConst₁ p α β₁ β₂ M * Γ₁ * T ^ (β₁ - 1 / 2 - δ) +
         shiftedSewingConst₁ p α β₁ β₂ M * Γ₂ * T ^ (β₂ - α - 1 / 2 - δ)) +
      sewingCB2 p α M η * (2 * T) ^ (1 / 2 + γ) * (shiftedSewingConst₂ β₂ * Γ₂) *
        T ^ (β₂ - α - (1 / 2 + γ) - δ) ≤
      (sewingCB1 p M * shiftedSewingConst₁ p α β₁ β₂ M * Real.sqrt (2 * T) *
          (T ^ (β₁ - 1 / 2 - δ) + T ^ (β₂ - α - 1 / 2 - δ)) +
        sewingCB2 p α M η * shiftedSewingConst₂ β₂ * (2 * T) ^ (1 / 2 + γ) *
          T ^ (β₂ - α - (1 / 2 + γ) - δ)) * (Γ₁ + Γ₂) := by
    have hnonneg : 0 ≤ sewingCB1 p M * shiftedSewingConst₁ p α β₁ β₂ M * Real.sqrt (2 * T) *
          (Γ₂ * T ^ (β₁ - 1 / 2 - δ) + Γ₁ * T ^ (β₂ - α - 1 / 2 - δ)) +
        sewingCB2 p α M η * shiftedSewingConst₂ β₂ * (2 * T) ^ (1 / 2 + γ) *
          T ^ (β₂ - α - (1 / 2 + γ) - δ) * Γ₁ := by positivity
    linarith
  have hδ_nn : 0 ≤ h ^ δ := by positivity
  calc _ ≤ (sewingCB1 p M * shiftedSewingConst₁ p α β₁ β₂ M * Real.sqrt (2 * T) *
          (T ^ (β₁ - 1 / 2 - δ) + T ^ (β₂ - α - 1 / 2 - δ)) +
        sewingCB2 p α M η * shiftedSewingConst₂ β₂ * (2 * T) ^ (1 / 2 + γ) *
          T ^ (β₂ - α - (1 / 2 + γ) - δ)) * (Γ₁ + Γ₂) / (1 - (2 : ℝ) ^ (-δ)) * h ^ δ := by
        gcongr
    _ = _ := by ring

/-- **Zero-limit characterization**: if the germ $A$ directly satisfies
$\|A_{s,t}\|_{L^p} \le \Gamma_1 (t - s)^{\beta_1}$ and
$\|P[A_{s,t} \mid \mathcal{F}_v]\|_{L^p} \le \Gamma_2 (s - v)^{-\alpha} (t - s)^{\beta_2}$ for
$M (t - s) \le s - v$, then any sewn process $\mathcal{A}$ vanishes $P$-a.e. at every
$t \in [0, T]$. -/
theorem ae_eq_zero_of_shiftedSewing_direct {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {𝒜 : ℝ → Ω → ℝ} {T p α β₁ β₂ M Γ₁ Γ₂ K₁ K₂ K₃ : ℝ} (hp : 2 ≤ p) (hΓ₁ : 0 ≤ Γ₁)
    (hΓ₂ : 0 ≤ Γ₂) (hM : 0 < M) (hα : 0 ≤ α) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂) (h0 : 𝒜 0 =ᵐ[P] 0)
    (hreg : ∀ t ∈ Icc 0 T, StronglyMeasurable[ℱ t] (𝒜 t) ∧ MemLp (𝒜 t) (ENNReal.ofReal p) P)
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (hA₁ : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
      eLpNorm (A s t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Γ₁ * (t - s) ^ β₁))
    (hA₂ : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[A s t | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂))
    (h1 : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
      eLpNorm (fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₁ * (t - s) ^ β₁ + K₂ * (t - s) ^ (β₂ - α)))
    (h2 : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[fun ω ↦ 𝒜 t ω - 𝒜 s ω - A s t ω | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K₃ * (s - v) ^ (-α) * (t - s) ^ β₂)) :
    ∀ t ∈ Icc 0 T, 𝒜 t =ᵐ[P] 0 :=
  shiftedStochasticSewing_unique hp hα hM hK₁ hK₂ hK₃ hΓ₁ le_rfl hΓ₂ hβ₁ hβα hβ₂ h0 .rfl hreg
    (fun _ _ ↦ ⟨stronglyMeasurable_const, MemLp.zero⟩) hA_Lp h1 h2
    (fun s t hs hst ht ↦ by
      have hneg : (fun ω ↦ (0 : ℝ → Ω → ℝ) t ω - (0 : ℝ → Ω → ℝ) s ω - A s t ω) = -A s t := by
        ext ω; simp
      change eLpNorm (fun ω ↦ (0 : ℝ → Ω → ℝ) t ω - (0 : ℝ → Ω → ℝ) s ω - A s t ω)
        (ENNReal.ofReal p) P ≤ _
      rw [hneg, eLpNorm_neg]
      simp only [zero_mul, add_zero]
      exact hA₁ hs hst ht)
    (fun v s t hv hvs hst ht hsh ↦ by
      have hneg : (fun ω ↦ (0 : ℝ → Ω → ℝ) t ω - (0 : ℝ → Ω → ℝ) s ω - A s t ω) = -A s t := by
        ext ω; simp
      change eLpNorm P[fun ω ↦ (0 : ℝ → Ω → ℝ) t ω - (0 : ℝ → Ω → ℝ) s ω - A s t ω | ℱ v]
        (ENNReal.ofReal p) P ≤ _
      rw [hneg, eLpNorm_congr_ae (condExp_neg _ _), eLpNorm_neg]
      exact hA₂ hv hvs hst ht hsh)

/-- **Zero-limit arbitrary-partition bound**: under the direct germ bounds on $A$, every finite
partition $\pi$ of $[0, T]$ with mesh at most $h > 0$ satisfies
$\|\sum_i A_{\pi_i, \pi_{i+1}}\|_{L^p} \le C_3 (\Gamma_1 + \Gamma_2) h^\delta$. -/
theorem eLpNorm_partitionSum_le_of_shiftedSewing {ℱ : Filtration ℝ mΩ} {A : ℝ → ℝ → Ω → ℝ}
    {T p α β₁ β₂ M Γ₁ Γ₂ : ℝ} (hT : 0 < T) (hp : 2 ≤ p) (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂)
    (hM : 0 < M) (hα : 0 ≤ α) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α)) (hβ₂ : 1 < β₂)
    (hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → StronglyMeasurable[ℱ t] (A s t))
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (hA₁ : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
      eLpNorm (A s t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Γ₁ * (t - s) ^ β₁))
    (hA₂ : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[A s t | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂))
    {n : ℕ} {π : Fin (n + 1) → ℝ} (hπ_mono : StrictMono π) (hπ0 : π 0 = 0)
    (hπT : π (Fin.last n) = T) {h : ℝ} (hh : 0 < h)
    (hmesh : ∀ i : Fin n, π i.succ - π i.castSucc ≤ h) :
    eLpNorm (fun ω ↦ ∑ i : Fin n, A (π i.castSucc) (π i.succ) ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (shiftedSewingPartitionConst p α β₁ β₂ M T * (Γ₁ + Γ₂) *
        h ^ shiftedSewingExponent α β₁ β₂) := by
  have hC₁ : 1 ≤ shiftedSewingConst₁ p α β₁ β₂ M :=
    one_le_two.trans (shiftedSewingConst₁_ge_two hβ₁ hβα hβ₂)
  have hC₂ : 1 ≤ shiftedSewingConst₂ β₂ := one_le_two.trans (shiftedSewingConst₂_ge_two hβ₂)
  have hbd := eLpNorm_sub_partitionSum_le_of_shiftedSewing (𝒜 := fun _ _ ↦ 0) hT hp hΓ₁ hΓ₂ hM hα
    hβ₁ hβα hβ₂ .rfl (fun _ _ ↦ ⟨stronglyMeasurable_const, MemLp.zero⟩) hA_sm hA_Lp
    (fun s t hs hst ht ↦ by
      rw [show (fun ω ↦ (0 : ℝ) - 0 - A s t ω) = -A s t by ext; simp, eLpNorm_neg]
      refine (hA₁ hs hst ht).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ Γ₂ * (t - s) ^ (β₂ - α) := by positivity
      have : 0 ≤ Γ₁ * (t - s) ^ β₁ := by positivity
      nlinarith)
    (fun v s t hv hvs hst ht hsh ↦ by
      rw [show (fun ω ↦ (0 : ℝ) - 0 - A s t ω) = -A s t by ext; simp,
        eLpNorm_congr_ae (condExp_neg _ _), eLpNorm_neg]
      refine (hA₂ hv hvs hst ht hsh).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂ := by positivity
      nlinarith)
    hπ_mono hπ0 hπT hh hmesh
  rw [show (fun ω ↦ (0 : ℝ) - ∑ i : Fin n, A (π i.castSucc) (π i.succ) ω) =
    -(fun ω ↦ ∑ i : Fin n, A (π i.castSucc) (π i.succ) ω) by ext; simp, eLpNorm_neg] at hbd
  exact hbd

/-- **Zero-limit uniform-partition bound**: specialization of
`eLpNorm_partitionSum_le_of_shiftedSewing` to the uniform $n$-grid $t_k = k T / n$ on $[0, T]$. -/
theorem eLpNorm_uniformPartitionSum_le_of_shiftedSewing {ℱ : Filtration ℝ mΩ}
    {A : ℝ → ℝ → Ω → ℝ} {T p α β₁ β₂ M Γ₁ Γ₂ : ℝ} (hT : 0 < T) (hp : 2 ≤ p) (hΓ₁ : 0 ≤ Γ₁)
    (hΓ₂ : 0 ≤ Γ₂) (hM : 0 < M) (hα : 0 ≤ α) (hβ₁ : 1 < 2 * β₁) (hβα : 1 < 2 * (β₂ - α))
    (hβ₂ : 1 < β₂) (hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → StronglyMeasurable[ℱ t] (A s t))
    (hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T → MemLp (A s t) (ENNReal.ofReal p) P)
    (hA₁ : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ T →
      eLpNorm (A s t) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Γ₁ * (t - s) ^ β₁))
    (hA₂ : ∀ ⦃v s t⦄, 0 ≤ v → v < s → s < t → t ≤ T → M * (t - s) ≤ s - v →
      eLpNorm (P[A s t | ℱ v]) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Γ₂ * (s - v) ^ (-α) * (t - s) ^ β₂))
    {n : ℕ} (hn : 0 < n) :
    eLpNorm (fun ω ↦ ∑ i : Fin n,
        A ((i.1 : ℝ) * T / (n : ℝ)) (((i.1 : ℝ) + 1) * T / (n : ℝ)) ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (shiftedSewingPartitionConst p α β₁ β₂ M T * (Γ₁ + Γ₂) *
        (T / (n : ℝ)) ^ shiftedSewingExponent α β₁ β₂) := by
  let π : Fin (n + 1) → ℝ := fun k ↦ (k.1 : ℝ) * T / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi_mono : StrictMono π := fun i j hij ↦ by
    dsimp only [π]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hT) hn_pos
  have hpi0 : π 0 = 0 := by simp [π]
  have hpiT : π (Fin.last n) = T := by
    dsimp only [π]; simp [mul_div_cancel_left₀ _ hn_pos.ne']
  have hbd := eLpNorm_partitionSum_le_of_shiftedSewing hT hp hΓ₁ hΓ₂ hM hα hβ₁ hβα hβ₂ hA_sm hA_Lp
    hA₁ hA₂ hpi_mono hpi0 hpiT (div_pos hT hn_pos) fun i ↦ le_of_eq (by
      dsimp only [π]; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring)
  simpa only [π, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hbd

end MainTheorems

/-! ### Nontrivial witnesses on the fair-coin space `Bool` -/

section Witnesses

/-- Nontrivial witness for `shiftedStochasticSewing` on the fair-coin probability space `Bool`
with a time-varying jump filtration: the discontinuous martingale germ $A_{s,t} = X_t - X_s$
jumping at $t = 1/2$ yields a sewn process $\mathcal{A}$ agreeing a.e. with $X$ on $[0, 1]$ and
satisfying $\|\mathcal{A}_1\|_{L^3} = 1 > 0$. -/
theorem exists_nontrivial_shiftedStochasticSewing_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Bool))
      (A : ℝ → ℝ → Bool → ℝ) (𝒜 : ℝ → Bool → ℝ),
      IsProbabilityMeasure P ∧ 𝒜 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, StronglyMeasurable[ℱ t] (𝒜 t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 𝒜 t =ᵐ[P]
        fun b ↦ if t < 1 / 2 then (0 : ℝ) else if b then 1 else -1) ∧
      eLpNorm (𝒜 1) (ENNReal.ofReal 3) P = 1 ∧
      ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 →
        eLpNorm (fun b ↦ 𝒜 t b - 𝒜 s b - A s t b) (ENNReal.ofReal 3) P = 0 := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℝ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t < 1 / 2 then ⊥ else inferInstance
      mono' := fun s t hst ↦ by
        dsimp only; split_ifs
        · exact le_rfl
        · exact bot_le
        · exfalso; linarith
        · exact le_rfl
      le' := fun t ↦ by split_ifs; exacts [bot_le, le_rfl] }
  let X : ℝ → Bool → ℝ := fun t b ↦ if t < 1 / 2 then 0 else if b then 1 else -1
  let A : ℝ → ℝ → Bool → ℝ := fun s t b ↦ X t b - X s b
  have hX_sm : ∀ t : ℝ, StronglyMeasurable[ℱ t] (X t) := fun t ↦ by
    by_cases ht : t < 1 / 2
    · have hℱ : ℱ t = ⊥ := ite_eq_left_iff.mpr fun h ↦ absurd ht h
      have hX : X t = 0 := by ext b; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
      rw [hℱ, hX]; exact stronglyMeasurable_const
    · have hℱ : ℱ t = (inferInstance : MeasurableSpace Bool) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h ht
      rw [hℱ]
      exact (measurable_of_finite (X t)).stronglyMeasurable
  have hX_Lp : ∀ t : ℝ, MemLp (X t) (ENNReal.ofReal 3) P := fun t ↦
    MemLp.of_bound (hX_sm t |>.mono (ℱ.le t)).aestronglyMeasurable 1 (.of_forall fun b ↦ by
      dsimp only [X]; split_ifs <;> simp)
  have hδ0 : ∀ s u t : ℝ, (fun b ↦ A s t b - A s u b - A u t b) = 0 := fun _ _ _ ↦ by
    ext b; simp [A]
  obtain ⟨𝒜, h0, hreg, h1, _, huniq⟩ := shiftedStochasticSewing (P := P) (ℱ := ℱ) (A := A) (T := 1)
    (p := 3) (α := 1 / 4) (β₁ := 3 / 4) (β₂ := 5 / 4) (M := 1) (Γ₁ := 0) (Γ₂ := 0)
    one_pos (by norm_num) le_rfl le_rfl one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun s t _ hst _ ↦ (hX_sm t).sub ((hX_sm s).mono (ℱ.mono hst.le)))
    (fun s t _ _ _ ↦ (hX_Lp t).sub (hX_Lp s))
    (fun s u t _ _ _ _ ↦ by rw [hδ0, eLpNorm_zero]; exact zero_le)
    (fun v s u t _ _ _ _ _ _ ↦ by rw [hδ0, condExp_zero, eLpNorm_zero]; exact zero_le)
  have hX_eq : ∀ t ∈ Icc (0 : ℝ) 1, 𝒜 t =ᵐ[P] X t := fun t ht ↦
    (huniq X (.of_forall fun b ↦ by simp [X]) (fun u _ ↦ ⟨hX_sm u, hX_Lp u⟩)
      ⟨0, 0, 0, le_rfl, le_rfl, le_rfl,
        fun s u _ _ _ ↦ by
          rw [show (fun b ↦ X u b - X s b - A s u b) = 0 by ext; simp [A], eLpNorm_zero]
          exact zero_le,
        fun v s u _ _ _ _ _ ↦ by
          rw [show (fun b ↦ X u b - X s b - A s u b) = 0 by ext; simp [A], condExp_zero,
            eLpNorm_zero]
          exact zero_le⟩ t ht).symm
  have hnorm1 : eLpNorm (𝒜 1) (ENNReal.ofReal 3) P = 1 := by
    rw [eLpNorm_congr_ae (hX_eq 1 ⟨zero_le_one, le_rfl⟩)]
    have habs : ∀ b : Bool, ‖X 1 b‖ₑ = 1 := fun b ↦ by cases b <;> norm_num [X]
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) ENNReal.ofReal_ne_top
      (hX_Lp 1).aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    simp_rw [habs]
    rw [lintegral_const, measure_univ, ENNReal.one_rpow, mul_one, ENNReal.one_rpow]
  refine ⟨P, ℱ, A, 𝒜, inferInstance, h0, fun t ht ↦ (hreg t ht).1, hX_eq, hnorm1,
    fun s t hs hst ht ↦ ?_⟩
  have hle := h1 hs hst ht
  simp only [zero_mul, add_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Nontrivial zero-limit witness for `eLpNorm_partitionSum_le_of_shiftedSewing` on the fair-coin
probability space `Bool`: the nonzero adapted germ $A_{s,t}(b) = \mathbf{1}_{t \ge 1/2}
(t - s)^{3/2} (-1)^b$ has strictly positive $L^3$ norm on $[1/2, 1]$, yet satisfies the direct
shifted sewing bounds with $\Gamma_1 = \Gamma_2 = 1$ and hence vanishing sewn limit and
$O(h^\delta)$ partition-sum decay for every partition of $[0, 1]$. -/
theorem exists_nontrivial_zeroLimit_shiftedSewing_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Bool))
      (A : ℝ → ℝ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → StronglyMeasurable[ℱ t] (A s t)) ∧
      0 < eLpNorm (A (1 / 2) 1) (ENNReal.ofReal 3) P ∧
      (∀ (n : ℕ) (π : Fin (n + 1) → ℝ), StrictMono π → π 0 = 0 → π (Fin.last n) = 1 →
        ∀ h > 0, (∀ i : Fin n, π i.succ - π i.castSucc ≤ h) →
        eLpNorm (fun b ↦ ∑ i : Fin n, A (π i.castSucc) (π i.succ) b) (ENNReal.ofReal 3) P ≤
          ENNReal.ofReal (shiftedSewingPartitionConst 3 (1 / 4) (3 / 4) (3 / 2) 1 1 * (1 + 1) *
            h ^ shiftedSewingExponent (1 / 4) (3 / 4) (3 / 2))) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℝ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t < 1 / 2 then ⊥ else inferInstance
      mono' := fun s t hst ↦ by
        dsimp only; split_ifs
        · exact le_rfl
        · exact bot_le
        · exfalso; linarith
        · exact le_rfl
      le' := fun t ↦ by split_ifs; exacts [bot_le, le_rfl] }
  let A : ℝ → ℝ → Bool → ℝ := fun s t b ↦
    if t < 1 / 2 then 0 else (t - s) ^ (3 / 2 : ℝ) * (if b then 1 else -1)
  have hA_sm : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ 1 → StronglyMeasurable[ℱ t] (A s t) :=
    fun s t _ _ _ ↦ by
      by_cases ht : t < 1 / 2
      · have hℱ : ℱ t = ⊥ := ite_eq_left_iff.mpr fun h ↦ absurd ht h
        have hA : A s t = 0 := by ext b; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
        rw [hℱ, hA]; exact stronglyMeasurable_const
      · have hℱ : ℱ t = (inferInstance : MeasurableSpace Bool) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h ht
        rw [hℱ]
        exact (measurable_of_finite (A s t)).stronglyMeasurable
  have hA_bdd : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ 1 →
      eLpNorm (A s t) (ENNReal.ofReal 3) P ≤ ENNReal.ofReal ((t - s) ^ (3 / 2 : ℝ)) :=
    fun s t hs hst ht ↦ by
      have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
      refine (eLpNorm_le_of_ae_bound (C := (t - s) ^ (3 / 2 : ℝ))
        (hA_sm hs hst ht |>.mono (ℱ.le t)).aestronglyMeasurable (.of_forall fun b ↦ ?_)).trans ?_
      · dsimp only [A]; split_ifs
        · rw [norm_zero]; positivity
        · rw [mul_one, Real.norm_of_nonneg (by positivity)]
        · rw [mul_neg_one, norm_neg, Real.norm_of_nonneg (by positivity)]
      · rw [measure_univ, ENNReal.one_rpow, one_mul]
  have hA_Lp : ∀ ⦃s t⦄, 0 ≤ s → s < t → t ≤ 1 → MemLp (A s t) (ENNReal.ofReal 3) P :=
    fun s t hs hst ht ↦ MemLp.of_bound (hA_sm hs hst ht |>.mono (ℱ.le t)).aestronglyMeasurable
      ((t - s) ^ (3 / 2 : ℝ)) (.of_forall fun b ↦ by
        have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
        dsimp only [A]; split_ifs
        · rw [norm_zero]; positivity
        · rw [mul_one, Real.norm_of_nonneg (by positivity)]
        · rw [mul_neg_one, norm_neg, Real.norm_of_nonneg (by positivity)])
  have hpos : 0 < eLpNorm (A (1 / 2) 1) (ENNReal.ofReal 3) P := by
    have habs : ∀ b : Bool, ‖A (1 / 2) 1 b‖ₑ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) :=
      fun b ↦ by
        have h12 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
        cases b <;> dsimp only [A] <;>
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        · simp only [one_div, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, eNorm_neg,
            Real.eNorm_eq_ofReal_abs]
          rw [abs_of_nonneg (by positivity)]
        · simp only [one_div, ↓reduceIte, mul_one, Real.eNorm_eq_ofReal_abs]
          rw [abs_of_nonneg (by positivity)]
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) ENNReal.ofReal_ne_top
      (hA_Lp (by norm_num) (by norm_num) le_rfl).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp_rw [habs]
    simp only [lintegral_const, measure_univ, mul_one,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (3 : ℝ) ≠ 0), ENNReal.rpow_one]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨P, ℱ, A, inferInstance, hA_sm, hpos, fun n π hmono h0 h1 h hh hmesh ↦
    eLpNorm_partitionSum_le_of_shiftedSewing one_pos (by norm_num) zero_le_one zero_le_one one_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA_sm hA_Lp
      (fun s t hs hst ht ↦ (hA_bdd hs hst ht).trans (ENNReal.ofReal_le_ofReal (by
        rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hst) (by linarith)
          (by norm_num))))
      (fun v s t hv hvs hst ht _ ↦ (eLpNorm_condExp_le_eLpNorm _ (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))).trans
        ((hA_bdd (hv.trans hvs.le) hst ht).trans (ENNReal.ofReal_le_ofReal (by
          have h1le : (1 : ℝ) ≤ (s - v) ^ (-(1 / 4 : ℝ)) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hvs) (by linarith)
              (by norm_num)
          have hnn : 0 ≤ (t - s) ^ (3 / 2 : ℝ) := by positivity
          nlinarith))))
      hmono h0 h1 hh hmesh⟩

end Witnesses

end ProbabilityTheory
