module

public import PaperLib.Probability.SublinearExpectation.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Jensen's Inequality and Integral Subadditivity for Sublinear Expectations

This module establishes Jensen's inequality for continuous, concave, nondecreasing functions on
`[0, ∞)` under Peng's axiomatic sublinear expectations (`ProbabilityTheory.IsSublinearExpectation`),
together with a Riemann-sum subadditivity inequality exchanging a sublinear expectation with an
interval integral for uniformly continuous families of bounded observables.

## Main declarations

* `ProbabilityTheory.IsSublinearExpectation.map_concave_le`:
  Jensen's inequality `Ehat (fun ω ↦ ρ (Z ω)) ≤ ρ (Ehat Z)` for a sublinear expectation `Ehat` on
  `Ω → ℝ`, a nonnegative observable `Z : Ω → ℝ`, and a continuous, concave, nondecreasing
  function `ρ : ℝ → ℝ` on `[0, ∞)`.
* `ProbabilityTheory.IsSublinearExpectation.integral_le`:
  exchange inequality `Ehat (fun ω ↦ ∫ r in a..b, f r ω) ≤ ∫ r in a..b, Ehat (f r)` for a
  uniformly equicontinuous family `f : ℝ → Ω → ℝ` of bounded observables on `[a, b]`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

section ConcaveJensen

private lemma concaveOn_Ici_zero_tangent_bound {ρ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici (0 : ℝ)) ρ) (hmono : MonotoneOn ρ (Ici (0 : ℝ)))
    {m : ℝ} (hm : 0 < m) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ z : ℝ, 0 ≤ z → ρ z ≤ ρ m + a * (z - m) := by
  have hm_mem : m ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr hm.le
  let S : Set ℝ := slope ρ m '' Ioi m
  have hS_ne : S.Nonempty := ⟨slope ρ m (m + 1), m + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨slope ρ m (m / 2), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [Set.mem_Ioi] at hw
    exact hconc.slope_anti hm_mem
      ⟨Set.mem_Ici.mpr (by linarith), by simp; linarith⟩
      ⟨Set.mem_Ici.mpr (by linarith), by simp; linarith⟩
      (by linarith)
  let a : ℝ := sSup S
  have ha_nonneg : 0 ≤ a := by
    have h1 : 0 ≤ slope ρ m (m + 1) := by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmono hm_mem (Set.mem_Ici.mpr (by linarith)) (by linarith)))
        (by linarith)
    exact h1.trans (le_csSup hS_bdd ⟨m + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩)
  refine ⟨a, ha_nonneg, fun z hz ↦ ?_⟩
  rcases lt_trichotomy z m with hzm | rfl | hmz
  · have ha_le : a ≤ slope ρ m z := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [Set.mem_Ioi] at hw
      exact hconc.slope_anti hm_mem
        ⟨Set.mem_Ici.mpr hz, by simp [hzm.ne]⟩
        ⟨Set.mem_Ici.mpr (by linarith), by simp; linarith⟩
        (hzm.trans hw).le
    rw [slope_def_field] at ha_le
    have hmul := mul_le_mul_of_nonpos_right ha_le (sub_nonpos.mpr hzm.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hzm.ne)] at hmul
    linarith
  · simp
  · have hle_a : slope ρ m z ≤ a := le_csSup hS_bdd ⟨z, Set.mem_Ioi.mpr hmz, rfl⟩
    rw [slope_def_field] at hle_a
    have hmul := mul_le_mul_of_nonneg_right hle_a (sub_nonneg.mpr hmz.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hmz.ne')] at hmul
    linarith

/-- **Jensen's inequality for concave functions under a sublinear expectation.**
For any sublinear expectation `Ehat` relative to the constant observable `1 : Ω → ℝ`, any
nonnegative observable `Z : Ω → ℝ`, and any continuous, concave, nondecreasing function
`ρ : ℝ → ℝ` on `[0, ∞)`, one has `Ehat (fun ω ↦ ρ (Z ω)) ≤ ρ (Ehat Z)`. -/
theorem IsSublinearExpectation.map_concave_le {Ω : Type*} {Ehat : (Ω → ℝ) → ℝ}
    (hE : IsSublinearExpectation (1 : Ω → ℝ) Ehat) {ρ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici (0 : ℝ)) ρ) (hcont : ContinuousOn ρ (Ici (0 : ℝ)))
    (hmono : MonotoneOn ρ (Ici (0 : ℝ))) {Z : Ω → ℝ} (hZ : ∀ ω, 0 ≤ Z ω) :
    Ehat (fun ω ↦ ρ (Z ω)) ≤ ρ (Ehat Z) := by
  have hEZ_nonneg : 0 ≤ Ehat Z := by
    calc (0 : ℝ) = Ehat 0 := hE.map_zero.symm
      _ ≤ Ehat Z := hE.monotone (fun ω ↦ hZ ω)
  have h_eps : ∀ ε : ℝ, 0 < ε → Ehat (fun ω ↦ ρ (Z ω)) ≤ ρ (Ehat Z + ε) := by
    intro ε hε
    let m : ℝ := Ehat Z + ε
    have hm : 0 < m := by linarith
    obtain ⟨a, ha_nonneg, htan⟩ := concaveOn_Ici_zero_tangent_bound hconc hmono hm
    have h_le_fun : (fun ω ↦ ρ (Z ω)) ≤ a • Z + (ρ m - a * m) • (1 : Ω → ℝ) := by
      intro ω
      have h1 := htan (Z ω) (hZ ω)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith
    calc Ehat (fun ω ↦ ρ (Z ω))
      _ ≤ Ehat (a • Z + (ρ m - a * m) • (1 : Ω → ℝ)) := hE.monotone h_le_fun
      _ = Ehat (a • Z) + (ρ m - a * m) := hE.map_add_smul (a • Z) (ρ m - a * m)
      _ = a * Ehat Z + (ρ m - a * m) := by rw [hE.map_smul_of_nonneg ha_nonneg Z]
      _ = ρ m - a * ε := by dsimp [m]; ring
      _ ≤ ρ m := by nlinarith
  have htend_arg : Tendsto (fun ε : ℝ ↦ Ehat Z + ε) (𝓝[>] 0) (𝓝[Ici (0 : ℝ)] (Ehat Z)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_⟩
    · simpa using tendsto_const_nhds.add
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    · change 0 ≤ Ehat Z + ε
      linarith
  have htend_val : Tendsto (fun ε : ℝ ↦ ρ (Ehat Z + ε)) (𝓝[>] 0) (𝓝 (ρ (Ehat Z))) :=
    (hcont (Ehat Z) hEZ_nonneg).tendsto.comp htend_arg
  exact ge_of_tendsto htend_val (eventually_nhdsWithin_of_forall h_eps)

end ConcaveJensen

section IntegralSubadditivity

private lemma isSublinearExpectation_finset_sum_le {Ω ι : Type*} {Ehat : (Ω → ℝ) → ℝ}
    (hE : IsSublinearExpectation (1 : Ω → ℝ) Ehat) (s : Finset ι) (g : ι → Ω → ℝ) :
    Ehat (∑ i ∈ s, g i) ≤ ∑ i ∈ s, Ehat (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hE.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hE.map_add_le (g a) (∑ i ∈ s, g i)).trans (by gcongr)

private lemma abs_sublinearExpectation_sub_le_of_uniform_bound {Ω : Type*} {Ehat : (Ω → ℝ) → ℝ}
    (hE : IsSublinearExpectation (1 : Ω → ℝ) Ehat) {X Y : Ω → ℝ} {δ : ℝ}
    (hδ : ∀ ω, |X ω - Y ω| ≤ δ) :
    |Ehat X - Ehat Y| ≤ δ := by
  have hXY : X ≤ Y + δ • (1 : Ω → ℝ) := fun ω ↦ by
    have h1 := (abs_le.mp (hδ ω)).2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  have hYX : Y ≤ X + δ • (1 : Ω → ℝ) := fun ω ↦ by
    have h1 := (abs_le.mp (hδ ω)).1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  have h1 : Ehat X ≤ Ehat Y + δ :=
    (hE.monotone hXY).trans_eq (hE.map_add_smul Y δ)
  have h2 : Ehat Y ≤ Ehat X + δ :=
    (hE.monotone hYX).trans_eq (hE.map_add_smul X δ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Integral subadditivity for sublinear expectations.**
If `a ≤ b` and `f : ℝ → Ω → ℝ` is uniformly equicontinuous in `r ∈ [a, b]` across `ω : Ω` with
every path `r ↦ f r ω` interval-integrable on `[a, b]`, then
`Ehat (fun ω ↦ ∫ r in a..b, f r ω) ≤ ∫ r in a..b, Ehat (f r)`. -/
theorem IsSublinearExpectation.integral_le {Ω : Type*} {Ehat : (Ω → ℝ) → ℝ}
    (hE : IsSublinearExpectation (1 : Ω → ℝ) Ehat) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → Ω → ℝ}
    (hf_int : ∀ ω, IntervalIntegrable (fun r ↦ f r ω) volume a b)
    (hf_unif : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b,
      |r - s| < δ → ∀ ω, |f r ω - f s ω| ≤ ε) :
    Ehat (fun ω ↦ ∫ r in a..b, f r ω) ≤ ∫ r in a..b, Ehat (f r) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same]
    exact hE.map_zero.le
  have hE_cont : ContinuousOn (fun r ↦ Ehat (f r)) (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    obtain ⟨δ, hδ, hbound⟩ := hf_unif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs hrs ↦ ?_⟩
    rw [Real.dist_eq] at hrs ⊢
    exact lt_of_le_of_lt
      (abs_sublinearExpectation_sub_le_of_uniform_bound hE (hbound s hs r hr hrs))
      (half_lt_self hε)
  have hE_int : IntervalIntegrable (fun r ↦ Ehat (f r)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hE_cont.integrableOn_Icc
  have hba : 0 < b - a := sub_pos.mpr hlt
  suffices h_eps : ∀ ε > 0,
      Ehat (fun ω ↦ ∫ r in a..b, f r ω) ≤ (∫ r in a..b, Ehat (f r)) + 2 * ε * (b - a) by
    by_contra! hgt
    let gap := Ehat (fun ω ↦ ∫ r in a..b, f r ω) - ∫ r in a..b, Ehat (f r)
    have hgap : 0 < gap := sub_pos.mpr hgt
    have h1 := h_eps (gap / (4 * (b - a))) (div_pos hgap (by positivity))
    have h2 : 2 * (gap / (4 * (b - a))) * (b - a) = gap / 2 := by
      field_simp [hba.ne']
      norm_num
    linarith
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf_unif ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  let h : ℝ := (b - a) / N
  have hh_pos : 0 < h := div_pos hba hN_pos
  have hh_lt_δ : h < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (b - a) / δ < N := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
    rw [div_lt_iff₀ hδ] at h1
    linarith
  let pt : ℕ → ℝ := fun k ↦ a + k * h
  have hpt_zero : pt 0 = a := by simp [pt]
  have hpt_N : pt N = b := by
    dsimp [pt, h]
    field_simp [hN_pos.ne']
    ring
  have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = h := fun k ↦ by
    dsimp [pt]; push_cast; ring
  have hpt_mem : ∀ k ≤ N, pt k ∈ Icc a b := by
    intro k hk
    refine ⟨?_, ?_⟩
    · dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
      have hkh : (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hkN hh_pos.le
      have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN_pos.ne'
      dsimp [pt]; linarith
  have h_sum_f : ∀ ω, ∫ r in a..b, f r ω =
      ∑ k ∈ Finset.range N, ∫ r in pt k..pt (k + 1), f r ω := by
    intro ω
    rw [← hpt_zero, ← hpt_N]
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      (hf_int ω).mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc (hpt_mem k (le_of_lt hk)))
          (Icc_subset_uIcc (hpt_mem (k + 1) hk)))
  have h_sum_E : ∫ r in a..b, Ehat (f r) =
      ∑ k ∈ Finset.range N, ∫ r in pt k..pt (k + 1), Ehat (f r) := by
    rw [← hpt_zero, ← hpt_N]
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      hE_int.mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc (hpt_mem k (le_of_lt hk)))
          (Icc_subset_uIcc (hpt_mem (k + 1) hk)))
  have h_piece_f : ∀ ω, ∀ k ∈ Finset.range N,
      ∫ r in pt k..pt (k + 1), f r ω ≤ h * f (pt k) ω + ε * h := by
    intro ω k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hle_pt : pt k ≤ pt (k + 1) := by linarith [hpt_step k]
    have hconst : ∫ _r in pt k..pt (k + 1), (f (pt k) ω + ε) =
        (pt (k + 1) - pt k) * (f (pt k) ω + ε) := by
      simp [intervalIntegral.integral_const, mul_add]
    have hmono_int := intervalIntegral.integral_mono_on (f := fun r ↦ f r ω)
      (g := fun _ ↦ f (pt k) ω + ε) hle_pt
      ((hf_int ω).mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc (hpt_mem k hkN.le))
          (Icc_subset_uIcc (hpt_mem (k + 1) hkN))))
      intervalIntegrable_const
      (fun r hr ↦ by
        have hr_mem : r ∈ Icc a b :=
          ⟨(hpt_mem k hkN.le).1.trans hr.1, hr.2.trans (hpt_mem (k + 1) hkN).2⟩
        have hdr : |r - pt k| < δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
          linarith [hr.2, hpt_step k, hh_lt_δ]
        have hb := (abs_le.mp (hbound r hr_mem (pt k) (hpt_mem k hkN.le) hdr ω)).2
        linarith)
    rw [hconst, hpt_step k] at hmono_int
    linarith
  have h_piece_E : ∀ k ∈ Finset.range N,
      h * Ehat (f (pt k)) ≤ (∫ r in pt k..pt (k + 1), Ehat (f r)) + ε * h := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hle_pt : pt k ≤ pt (k + 1) := by linarith [hpt_step k]
    have hconst : ∫ _r in pt k..pt (k + 1), (Ehat (f (pt k)) - ε) =
        (pt (k + 1) - pt k) * (Ehat (f (pt k)) - ε) := by
      simp [intervalIntegral.integral_const, mul_sub]
    have hmono_int := intervalIntegral.integral_mono_on (f := fun _ ↦ Ehat (f (pt k)) - ε)
      (g := fun r ↦ Ehat (f r)) hle_pt
      intervalIntegrable_const
      (hE_int.mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc (hpt_mem k hkN.le))
          (Icc_subset_uIcc (hpt_mem (k + 1) hkN))))
      (fun r hr ↦ by
        have hr_mem : r ∈ Icc a b :=
          ⟨(hpt_mem k hkN.le).1.trans hr.1, hr.2.trans (hpt_mem (k + 1) hkN).2⟩
        have hdr : |r - pt k| < δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
          linarith [hr.2, hpt_step k, hh_lt_δ]
        have hb := (abs_le.mp
          (abs_sublinearExpectation_sub_le_of_uniform_bound hE
            (hbound r hr_mem (pt k) (hpt_mem k hkN.le) hdr))).1
        linarith)
    rw [hconst, hpt_step k] at hmono_int
    linarith
  have h_dom : (fun ω ↦ ∫ r in a..b, f r ω) ≤
      (∑ k ∈ Finset.range N, h • f (pt k)) + (ε * (b - a)) • (1 : Ω → ℝ) := by
    intro ω
    dsimp only
    rw [h_sum_f ω]
    have h1 : ∑ k ∈ Finset.range N, ∫ r in pt k..pt (k + 1), f r ω ≤
        ∑ k ∈ Finset.range N, (h * f (pt k) ω + ε * h) :=
      Finset.sum_le_sum fun k hk ↦ h_piece_f ω k hk
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hNh : (N : ℝ) * (ε * h) = ε * (b - a) := by
      calc (N : ℝ) * (ε * h) = ε * ((N : ℝ) * h) := by ring
        _ = ε * (b - a) := by rw [mul_div_cancel₀ _ hN_pos.ne']
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  calc Ehat (fun ω ↦ ∫ r in a..b, f r ω)
    _ ≤ Ehat ((∑ k ∈ Finset.range N, h • f (pt k)) + (ε * (b - a)) • (1 : Ω → ℝ)) :=
      hE.monotone h_dom
    _ = Ehat (∑ k ∈ Finset.range N, h • f (pt k)) + ε * (b - a) :=
      hE.map_add_smul _ _
    _ ≤ (∑ k ∈ Finset.range N, Ehat (h • f (pt k))) + ε * (b - a) := by
      gcongr
      exact isSublinearExpectation_finset_sum_le hE _ _
    _ = (∑ k ∈ Finset.range N, h * Ehat (f (pt k))) + ε * (b - a) := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact hE.map_smul_of_nonneg hh_pos.le (f (pt k))
    _ ≤ (∑ k ∈ Finset.range N, ((∫ r in pt k..pt (k + 1), Ehat (f r)) + ε * h)) +
        ε * (b - a) := by
      gcongr with k hk
      exact h_piece_E k hk
    _ = (∫ r in a..b, Ehat (f r)) + 2 * ε * (b - a) := by
      rw [Finset.sum_add_distrib, ← h_sum_E, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hNh : (N : ℝ) * (ε * h) = ε * (b - a) := by
        calc (N : ℝ) * (ε * h) = ε * ((N : ℝ) * h) := by ring
          _ = ε * (b - a) := by rw [mul_div_cancel₀ _ hN_pos.ne']
      linarith

end IntegralSubadditivity

end ProbabilityTheory
