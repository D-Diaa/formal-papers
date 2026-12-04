module

public import PaperLib.Analysis.AnalyticOMinimality.RexpBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Logarithmic Derivative Estimates and Valuation Property Along a New Value

Establishes the real-analysis window estimates, elementary window transfer, logarithmic derivative
finiteness and rationality, the valuation property along a new value
`Real.valuation_property_of_not_mem_valMap_range`, and the no-logarithmic-derivative-unit lemma
`Real.no_log_deriv_unit_of_not_mem_valMap_range` for models of `Th(ℝ_rexp)`.
-/

open scoped Topology
open FirstOrder FirstOrder.Language

namespace Real

private noncomputable abbrev Lr : Language := realExpansion rexpFunctionFamily

private lemma snoc1_0 {α : Type*} (xs : Fin 0 → α) (x0 : α) :
    Fin.snoc (α := fun _ ↦ α) xs x0 (0 : Fin 1) = x0 := by
  change Fin.snoc (α := fun _ ↦ α) xs x0 (Fin.last 0) = x0
  exact Fin.snoc_last (α := fun _ ↦ α) x0 xs

private lemma snoc2_0 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (0 : Fin 2) = x0 := by
  change Fin.snoc (α := fun _ ↦ α)
    (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (0 : Fin 1).castSucc = x0
  rw [Fin.snoc_castSucc, snoc1_0]

private lemma snoc2_1 {α : Type*} (xs : Fin 0 → α) (x0 x1 : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (1 : Fin 2) = x1 := by
  change Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs x0) x1 (Fin.last 1) = x1
  exact Fin.snoc_last (α := fun _ ↦ α) x1 (Fin.snoc (α := fun _ ↦ α) xs x0)

private lemma snoc1_map {α β : Type*} (f : α → β) {k : ℕ} (a : Fin k → α) (x : α) :
    (fun j : Fin (k + 1) ↦ f (Fin.snoc (α := fun _ ↦ α) a x j)) =
      Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x) :=
  Fin.comp_snoc f a x

private lemma snoc2_map {α β : Type*} (f : α → β) {k : ℕ} (a : Fin k → α) (x y : α) :
    (fun j : Fin (k + 2) ↦
      f (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) a x) y j)) =
      Fin.snoc (α := fun _ ↦ β)
        (Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x)) (f y) := by
  rw [snoc1_map, snoc1_map]

private lemma snoc4_map {α β : Type*} (f : α → β) {k : ℕ}
    (a : Fin k → α) (x y z w : α) :
    (fun j : Fin (k + 4) ↦ f (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) a x) y) z) w j)) =
      Fin.snoc (α := fun _ ↦ β) (Fin.snoc (α := fun _ ↦ β)
        (Fin.snoc (α := fun _ ↦ β) (Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x))
          (f y)) (f z)) (f w) := by
  rw [snoc2_map, snoc2_map]

/-! ### Section 1: Real-Analysis Ratio, Difference, and Asymptotic Helpers -/

private lemma real_ratio_ge_rpow_of_logDeriv_ge {u R c : ℝ} (hu : 0 < u) (hR : 4 < R)
    {f : ℝ → ℝ}
    (hdiff : ∀ s ∈ Set.Ioo u (R * u), DifferentiableAt ℝ f s)
    (hpos : ∀ s ∈ Set.Ioo u (R * u), 0 < f s)
    (hge : ∀ s ∈ Set.Ioo u (R * u), c * f s ≤ s * deriv f s) :
    (R / 4) ^ c ≤ f ((R / 2) * u) / f (2 * u) := by
  let a : ℝ := 2 * u
  let b : ℝ := (R / 2) * u
  have hab : a < b := by dsimp only [a, b]; nlinarith
  have hsub : Set.Icc a b ⊆ Set.Ioo u (R * u) := fun s hs ↦
    ⟨by dsimp only [a] at hs; linarith [hs.1], by dsimp only [b] at hs; nlinarith [hs.2]⟩
  let h : ℝ → ℝ := fun s ↦ Real.log (f s) - c * Real.log s
  have hh_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivAt h (deriv f s / f s - c / s) s := fun s hs ↦ by
    have hsI : s ∈ Set.Ioo u (R * u) := hsub hs
    have hs_pos : 0 < s := hu.trans hsI.1
    have hf_pos : 0 < f s := hpos s hsI
    have h1 : HasDerivAt (fun t ↦ Real.log (f t)) (deriv f s / f s) s :=
      (hdiff s hsI).hasDerivAt.log hf_pos.ne'
    have h2 : HasDerivAt (fun t ↦ c * Real.log t) (c / s) s :=
      ((Real.hasDerivAt_log hs_pos.ne').const_mul c).congr_deriv (div_eq_mul_inv c s).symm
    exact h1.sub h2
  have hmono : MonotoneOn h (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hsI : s ∈ Set.Ioo u (R * u) := hsub (interior_subset hs)
    have hs_pos : 0 < s := hu.trans hsI.1
    have hf_pos : 0 < f s := hpos s hsI
    rw [(hh_deriv s (interior_subset hs)).deriv]
    have hnum : 0 ≤ s * deriv f s - c * f s := sub_nonneg.mpr (hge s hsI)
    have hden : 0 < s * f s := mul_pos hs_pos hf_pos
    have hrew : deriv f s / f s - c / s = (s * deriv f s - c * f s) / (s * f s) := by
      field_simp [hs_pos.ne', hf_pos.ne']
    rw [hrew]
    exact div_nonneg hnum hden.le
  have hle : h a ≤ h b := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hfa_pos : 0 < f a := hpos a (hsub ⟨le_rfl, hab.le⟩)
  have hfb_pos : 0 < f b := hpos b (hsub ⟨hab.le, le_rfl⟩)
  have hR4 : 0 < R / 4 := by linarith
  have hba : b / a = R / 4 := by dsimp only [a, b]; field_simp [hu.ne']; ring
  have hlog_le : Real.log ((R / 4) ^ c) ≤ Real.log (f b / f a) := by
    rw [Real.log_rpow hR4, Real.log_div hfb_pos.ne' hfa_pos.ne', ← hba,
      Real.log_div hb_pos.ne' ha_pos.ne']
    dsimp only [h] at hle
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (Real.rpow_pos_of_pos hR4 c), Real.exp_log (div_pos hfb_pos hfa_pos)] at hexp

private lemma real_ratio_le_rpow_of_logDeriv_le {u R c : ℝ} (hu : 0 < u) (hR : 4 < R)
    {f : ℝ → ℝ}
    (hdiff : ∀ s ∈ Set.Ioo u (R * u), DifferentiableAt ℝ f s)
    (hpos : ∀ s ∈ Set.Ioo u (R * u), 0 < f s)
    (hle : ∀ s ∈ Set.Ioo u (R * u), s * deriv f s ≤ c * f s) :
    f ((R / 2) * u) / f (2 * u) ≤ (R / 4) ^ c := by
  let g : ℝ → ℝ := fun s ↦ (f s)⁻¹
  have hg_diff : ∀ s ∈ Set.Ioo u (R * u), DifferentiableAt ℝ g s :=
    fun s hs ↦ (hdiff s hs).inv (hpos s hs).ne'
  have hg_pos : ∀ s ∈ Set.Ioo u (R * u), 0 < g s := fun s hs ↦ inv_pos.mpr (hpos s hs)
  have hg_ge : ∀ s ∈ Set.Ioo u (R * u), (-c) * g s ≤ s * deriv g s := fun s hs ↦ by
    have hfp : 0 < f s := hpos s hs
    have hdg : deriv g s = -(deriv f s) / (f s) ^ 2 := ((hdiff s hs).hasDerivAt.inv hfp.ne').deriv
    rw [hdg]
    have h1 := hle s hs
    have hsq : 0 < (f s) ^ 2 := sq_pos_of_pos hfp
    have hrew : s * (-(deriv f s) / f s ^ 2) = -(s * deriv f s) / f s ^ 2 := by ring
    rw [hrew, le_div_iff₀ hsq]
    dsimp only [g]
    have hrew2 : -c * (f s)⁻¹ * f s ^ 2 = -(c * f s) := by field_simp [hfp.ne']
    linarith [hrew2]
  have hres := real_ratio_ge_rpow_of_logDeriv_ge hu hR hg_diff hg_pos hg_ge
  have ha_in : 2 * u ∈ Set.Ioo u (R * u) := ⟨by linarith, by nlinarith⟩
  have hb_in : (R / 2) * u ∈ Set.Ioo u (R * u) := ⟨by nlinarith, by nlinarith⟩
  have hfa : 0 < f (2 * u) := hpos _ ha_in
  have hfb : 0 < f ((R / 2) * u) := hpos _ hb_in
  have hR4 : 0 < R / 4 := by linarith
  have hgr : g ((R / 2) * u) / g (2 * u) = (f ((R / 2) * u) / f (2 * u))⁻¹ := by
    dsimp only [g]; field_simp [hfa.ne', hfb.ne']
  rw [hgr, Real.rpow_neg hR4.le] at hres
  have hinv := inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hR4 c)) hres
  rwa [inv_inv, inv_inv] at hinv

private lemma real_diff_ge_of_mul_deriv_ge {v R c : ℝ} (hv : 0 < v) (hR : 4 < R)
    {g : ℝ → ℝ}
    (hdiff : ∀ s ∈ Set.Ioo v (R * v), DifferentiableAt ℝ g s)
    (hge : ∀ s ∈ Set.Ioo v (R * v), c ≤ s * deriv g s) :
    c * Real.log (R / 4) ≤ g ((R / 2) * v) - g (2 * v) := by
  let a : ℝ := 2 * v
  let b : ℝ := (R / 2) * v
  have hab : a < b := by dsimp only [a, b]; nlinarith
  have hsub : Set.Icc a b ⊆ Set.Ioo v (R * v) := fun s hs ↦
    ⟨by dsimp only [a] at hs; linarith [hs.1], by dsimp only [b] at hs; nlinarith [hs.2]⟩
  let h : ℝ → ℝ := fun s ↦ g s - c * Real.log s
  have hh_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt h (deriv g s - c / s) s := fun s hs ↦ by
    have hs_pos : 0 < s := hv.trans (hsub hs).1
    have h1 := (hdiff s (hsub hs)).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ c * Real.log t) (c / s) s :=
      ((Real.hasDerivAt_log hs_pos.ne').const_mul c).congr_deriv (div_eq_mul_inv c s).symm
    exact h1.sub h2
  have hmono : MonotoneOn h (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hsI : s ∈ Set.Ioo v (R * v) := hsub (interior_subset hs)
    have hs_pos : 0 < s := hv.trans hsI.1
    rw [(hh_deriv s (interior_subset hs)).deriv]
    have hrew : deriv g s - c / s = (s * deriv g s - c) / s := by field_simp [hs_pos.ne']
    rw [hrew]
    exact div_nonneg (sub_nonneg.mpr (hge s hsI)) hs_pos.le
  have hle : h a ≤ h b := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hba : b / a = R / 4 := by dsimp only [a, b]; field_simp [hv.ne']; ring
  rw [← hba, Real.log_div hb_pos.ne' ha_pos.ne']
  dsimp only [h] at hle
  linarith

private lemma real_diff_le_of_mul_deriv_le {v R c : ℝ} (hv : 0 < v) (hR : 4 < R)
    {g : ℝ → ℝ}
    (hdiff : ∀ s ∈ Set.Ioo v (R * v), DifferentiableAt ℝ g s)
    (hle : ∀ s ∈ Set.Ioo v (R * v), s * deriv g s ≤ c) :
    g ((R / 2) * v) - g (2 * v) ≤ c * Real.log (R / 4) := by
  have hres := real_diff_ge_of_mul_deriv_ge hv hR (g := fun s ↦ -g s) (c := -c)
    (fun s hs ↦ (hdiff s hs).neg) (fun s hs ↦ by
      change -c ≤ s * deriv (-g) s; rw [deriv.neg]
      linarith [hle s hs])
  linarith

private lemma not_eventuallyDefinable_of_ge_rpow_self {H : ℝ → ℝ}
    (hH : rexpOMinimalStructure.IsEventuallyDefinableFun H)
    (hge : ∀ R : ℝ, 4 < R → (R / 4) ^ R ≤ H R) : False := by
  obtain ⟨N, hN⟩ := isPolynomiallyBounded_rexpOMinimalStructure H hH
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hN
  let R : ℝ := max (max R₀ 16) (2 * (N : ℝ) + 2)
  have hR_R0 : R₀ ≤ R := (le_max_left R₀ 16).trans (le_max_left _ _)
  have hR_16 : 16 ≤ R := (le_max_right R₀ 16).trans (le_max_left _ _)
  have hR_N : 2 * (N : ℝ) + 2 ≤ R := le_max_right _ _
  have hR_gt1 : 1 < R := by linarith
  have hR4_ge1 : (1 : ℝ) ≤ R / 4 := by linarith
  have hR_le_sq : R ≤ (R / 4) ^ 2 := by nlinarith
  have hpow_lt : R ^ N < R ^ (N + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos (by linarith) N) hR_gt1
  have hpow_le : R ^ (N + 1) ≤ (R / 4) ^ R := calc
    R ^ (N + 1) ≤ ((R / 4) ^ 2) ^ (N + 1) := pow_le_pow_left₀ (by linarith) hR_le_sq (N + 1)
    _ = (R / 4) ^ (2 * N + 2) := by rw [← pow_mul]; ring_nf
    _ = (R / 4) ^ ((2 * N + 2 : ℕ) : ℝ) := (Real.rpow_natCast (R / 4) (2 * N + 2)).symm
    _ ≤ (R / 4) ^ R := Real.rpow_le_rpow_of_exponent_le hR4_ge1 (by push_cast; exact hR_N)
  have hH_ge : (R / 4) ^ R ≤ H R := hge R (by linarith)
  have hH_le : |H R| ≤ R ^ N := hR₀ R hR_R0
  linarith [le_abs_self (H R)]

private lemma rat_of_eventuallyDefinable_rpow_pinch {H : ℝ → ℝ} {r : ℝ}
    (hH : rexpOMinimalStructure.IsEventuallyDefinableFun H)
    (hlo : ∀ R : ℝ, 4 < R → (R / 4) ^ (r - 1 / R) ≤ H R)
    (hhi : ∀ R : ℝ, 4 < R → H R ≤ (R / 4) ^ (r + 1 / R)) :
    ∃ q : ℚ, (q : ℝ) = r := by
  have hH_pos : ∀ R : ℝ, 4 < R → 0 < H R := fun R hR ↦
    (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < R / 4) _).trans_le (hlo R hR)
  have hne : ∀ᶠ R in Filter.atTop, H R ≠ 0 :=
    (Filter.eventually_gt_atTop (4 : ℝ)).mono fun R hR ↦ (hH_pos R hR).ne'
  obtain ⟨_, _, _, _, _, e, ⟨c, ⟨he_mem, hc_ne, htend, _, _⟩, _⟩, _⟩ :=
    OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
      isPolynomiallyBounded_rexpOMinimalStructure hH hne
  have hc_pos : 0 < c := by
    have hc_nonneg : 0 ≤ c := ge_of_tendsto htend <|
      (Filter.eventually_gt_atTop (4 : ℝ)).mono fun R hR ↦
        mul_nonneg (hH_pos R hR).le (Real.rpow_nonneg (by linarith) (-e))
    exact lt_of_le_of_ne hc_nonneg hc_ne.symm
  have htend_e : Filter.Tendsto (fun R : ℝ ↦ Real.log (H R) / Real.log R)
      Filter.atTop (𝓝 e) := by
    have hlogc : Filter.Tendsto (fun R : ℝ ↦ Real.log (H R * R ^ (-e)))
        Filter.atTop (𝓝 (Real.log c)) :=
      (Real.continuousAt_log hc_pos.ne').tendsto.comp htend
    have hdiv0 : Filter.Tendsto (fun R : ℝ ↦ Real.log (H R * R ^ (-e)) / Real.log R)
        Filter.atTop (𝓝 0) :=
      hlogc.div_atTop Real.tendsto_log_atTop
    have hev : (fun R : ℝ ↦ Real.log (H R * R ^ (-e)) / Real.log R + e) =ᶠ[Filter.atTop]
        (fun R : ℝ ↦ Real.log (H R) / Real.log R) := by
      filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      have hlogR_ne : Real.log R ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [Real.log_mul (hH_pos R hR).ne' (Real.rpow_pos_of_pos hR_pos (-e)).ne',
        Real.log_rpow hR_pos]
      field_simp [hlogR_ne]
      ring
    have hadd := hdiv0.add (tendsto_const_nhds (x := e))
    rw [zero_add] at hadd
    exact hadd.congr' hev
  have h1_div_R : Filter.Tendsto (fun R : ℝ ↦ 1 / R) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hlog4_div : Filter.Tendsto (fun R : ℝ ↦ 1 - Real.log 4 / Real.log R)
      Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have htend_lo : Filter.Tendsto
      (fun R : ℝ ↦ (r - 1 / R) * (1 - Real.log 4 / Real.log R)) Filter.atTop (𝓝 r) := by
    simpa only [sub_zero, mul_one] using (tendsto_const_nhds.sub h1_div_R).mul hlog4_div
  have htend_hi : Filter.Tendsto
      (fun R : ℝ ↦ (r + 1 / R) * (1 - Real.log 4 / Real.log R)) Filter.atTop (𝓝 r) := by
    simpa only [add_zero, mul_one] using (tendsto_const_nhds.add h1_div_R).mul hlog4_div
  have hlog_rew : ∀ (R s : ℝ), 4 < R →
      Real.log ((R / 4) ^ s) / Real.log R = s * (1 - Real.log 4 / Real.log R) := fun R s hR ↦ by
    have hR_pos : 0 < R := by linarith
    have hR4_pos : 0 < R / 4 := by linarith
    have hlogR_ne : Real.log R ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_rpow hR4_pos, Real.log_div hR_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
    field_simp [hlogR_ne]
  have hle_lo : ∀ᶠ R in Filter.atTop,
      (r - 1 / R) * (1 - Real.log 4 / Real.log R) ≤ Real.log (H R) / Real.log R := by
    filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with R hR
    rw [← hlog_rew R (r - 1 / R) hR]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) (hlo R hR))
      (Real.log_pos (by linarith)).le
  have hle_hi : ∀ᶠ R in Filter.atTop,
      Real.log (H R) / Real.log R ≤ (r + 1 / R) * (1 - Real.log 4 / Real.log R) := by
    filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with R hR
    rw [← hlog_rew R (r + 1 / R) hR]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (hH_pos R hR) (hhi R hR))
      (Real.log_pos (by linarith)).le
  have htend_r := tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi hle_lo hle_hi
  have hre : r = e := tendsto_nhds_unique htend_r htend_e
  rw [hre]; rwa [definableExponents_rexpOMinimalStructure] at he_mem

private lemma not_eventuallyDefinable_of_log_pinch {L : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hL : rexpOMinimalStructure.IsEventuallyDefinableFun L)
    (hlo : ∀ R : ℝ, 4 < R → (r₀ / 2) * Real.log (R / 4) ≤ L R)
    (hhi : ∀ R : ℝ, 4 < R → L R ≤ (2 * r₀) * Real.log (R / 4)) : False := by
  have hL_pos : ∀ᶠ R in Filter.atTop, 0 < L R :=
    (Filter.eventually_gt_atTop (8 : ℝ)).mono fun R hR ↦ by
      have hlog : 0 < Real.log (R / 4) := Real.log_pos (by linarith)
      exact (mul_pos (half_pos hr₀) hlog).trans_le (hlo R (by linarith))
  have hne : ∀ᶠ R in Filter.atTop, L R ≠ 0 := hL_pos.mono fun _ h ↦ h.ne'
  obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, htend, _, _⟩, _⟩, _⟩ :=
    OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded
      isPolynomiallyBounded_rexpOMinimalStructure hL hne
  have hc_pos : 0 < c := by
    have hc_nn : 0 ≤ c := ge_of_tendsto htend <|
      (hL_pos.and (Filter.eventually_gt_atTop (4 : ℝ))).mono fun R ⟨h1, h2⟩ ↦
        mul_nonneg h1.le (Real.rpow_nonneg (by linarith) (-e))
    exact lt_of_le_of_ne hc_nn hc_ne.symm
  have hlogR4_atTop : Filter.Tendsto (fun R : ℝ ↦ Real.log (R / 4))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) Filter.tendsto_id)
  rcases lt_trichotomy e 0 with he_neg | rfl | he_pos
  · have hpow_atTop : Filter.Tendsto (fun R : ℝ ↦ R ^ (-e)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (neg_pos.mpr he_neg)
    have hprod : Filter.Tendsto (fun R : ℝ ↦ (r₀ / 2) * Real.log (R / 4) * R ^ (-e))
        Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (half_pos hr₀) hlogR4_atTop).atTop_mul_atTop₀ hpow_atTop
    have hL_atTop : Filter.Tendsto (fun R : ℝ ↦ L R * R ^ (-e)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono' Filter.atTop
        ((Filter.eventually_gt_atTop (4 : ℝ)).mono fun R hR ↦
          mul_le_mul_of_nonneg_right (hlo R hR) (Real.rpow_nonneg (by linarith) (-e))) hprod
    exact not_tendsto_nhds_of_tendsto_atTop hL_atTop c htend
  · have hL_atTop : Filter.Tendsto L Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono' Filter.atTop
        ((Filter.eventually_gt_atTop (4 : ℝ)).mono fun R hR ↦ hlo R hR)
        (Filter.Tendsto.const_mul_atTop (half_pos hr₀) hlogR4_atTop)
    have htend0 : Filter.Tendsto L Filter.atTop (𝓝 c) := by
      refine htend.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with R _
      simp
    exact not_tendsto_nhds_of_tendsto_atTop hL_atTop c htend0
  · have hlo_zero : Filter.Tendsto (fun R : ℝ ↦ Real.log R / R ^ e) Filter.atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop he_pos).tendsto_div_nhds_zero
    have hmul0 : Filter.Tendsto (fun R : ℝ ↦ (2 * r₀) * (Real.log R / R ^ e))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hlo_zero.const_mul (2 * r₀)
    have hle_ev : ∀ᶠ R in Filter.atTop,
        L R * R ^ (-e) ≤ (2 * r₀) * (Real.log R / R ^ e) := by
      filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      have hlog_le : Real.log (R / 4) ≤ Real.log R :=
        Real.log_le_log (by linarith) (by linarith)
      have hrpow : R ^ (-e) = (R ^ e)⁻¹ := Real.rpow_neg hR_pos.le e
      calc L R * R ^ (-e)
          ≤ (2 * r₀) * Real.log (R / 4) * R ^ (-e) :=
            mul_le_mul_of_nonneg_right (hhi R hR) (Real.rpow_nonneg hR_pos.le (-e))
        _ ≤ (2 * r₀) * Real.log R * R ^ (-e) := by
            gcongr
        _ = (2 * r₀) * (Real.log R / R ^ e) := by
            rw [hrpow, div_eq_mul_inv, mul_assoc]
    have hle_c : c ≤ 0 := le_of_tendsto_of_tendsto htend hmul0 hle_ev
    exact (lt_of_lt_of_le hc_pos hle_c).false

/-! ### Section 2: Elementary Transfer & Window Combinators -/

private lemma realize_real_of_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {m : ℕ} (φ : Lr.Formula (Fin m)) (r : Fin m → ℝ)
    (hK : φ.Realize (fun i ↦ rexpRealHom K (r i))) :
    φ.Realize r := by
  by_contra hnot
  let χ : Lr.Formula (Fin 0) :=
    ∼ (φ.subst (fun i : Fin m ↦ reConstTerm rexpFunctionFamily (r i)))
  have hreal : ∀ z : Fin 0 → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_subst]
    have hfn : (fun i : Fin m ↦ (reConstTerm rexpFunctionFamily (r i)).realize z) = r := by
      ext i; simp [realize_reConstTerm, real_funMap_const]
    rw [hfn]
    exact hnot
  have hK' := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier K) χ hreal Fin.elim0
  rw [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_subst] at hK'
  have hfnK : (fun i : Fin m ↦
      (reConstTerm rexpFunctionFamily (r i)).realize (Fin.elim0 : Fin 0 → RexpCarrier K)) =
      fun i ↦ rexpRealHom K (r i) := by
    ext i; simp [realize_reConstTerm, rc_funMap_const]
  rw [hfnK] at hK'
  exact hK' hK

private lemma evalTot_mk_real {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → ℝ) (x : ℝ) :
    evalTot ψ (fun i ↦ (RexpCarrier.equiv ℝ) (a i)) ((RexpCarrier.equiv ℝ) x) =
      (RexpCarrier.equiv ℝ) (evalTot ψ a x) := by
  let e := (RexpCarrier.equiv ℝ).toElementaryEmbedding
  rw [evalTot_eq_iff]
  have h := (e.map_formula (totGraphForm ψ)
    (Fin.snoc (Fin.snoc a x) (evalTot ψ a x))).mpr (evalTot_spec ψ a x)
  change (totGraphForm ψ).Realize
    (fun j ↦ e (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) a x) (evalTot ψ a x) j)) at h
  rwa [snoc2_map] at h

private lemma evalTot_shiftScaleForm_real {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → ℝ) (c ε x : ℝ) :
    evalTot (shiftScaleForm ψ) (Fin.snoc (Fin.snoc a c) ε) x = evalTot ψ a (c + ε * x) := by
  have _ : ℝ ⊨ realExpansionTheory rexpFunctionFamily := by
    rw [realExpansionTheory_def]; infer_instance
  have hreal (r : ℝ) : (RexpCarrier.equiv ℝ) r = rexpRealHom ℝ r := by
    have h := (RexpCarrier.equiv ℝ).map_fun (RealExpansionFunc.constSym r) Fin.elim0
    rw [show (RexpCarrier.equiv ℝ) ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _] at h
    simpa [real_funMap_const, rc_funMap_const] using h
  have h1 := evalTot_shiftScaleForm_rc (K := ℝ) ψ
    (fun i ↦ (RexpCarrier.equiv ℝ) (a i)) ((RexpCarrier.equiv ℝ) c)
    ((RexpCarrier.equiv ℝ) ε) ((RexpCarrier.equiv ℝ) x)
  rw [← snoc2_map (RexpCarrier.equiv ℝ) a c ε, evalTot_mk_real,
    hreal c, hreal ε, hreal x, ← map_mul, ← map_add, ← hreal, evalTot_mk_real] at h1
  exact (RexpCarrier.equiv ℝ).injective h1

/-- **Affine-Input Derivative Rule Transfer**: in any model `P ⊨ Th(ℝ_rexp)`, if `evalTot ψ a`
is
differentiable at `c + ε * x`, then `shiftScaleForm ψ` with parameters `(a, c, ε)` is
differentiable at `x` with derivative `ε * derivTot ψ a (c + ε * x)`. -/
public theorem derivTot_shiftScaleForm_rc {P : Type*}
    [(realExpansion rexpFunctionFamily).Structure P] [P ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier P) (c ε : RexpCarrier P) {x : RexpCarrier P}
    (hd : (isDiffAtForm ψ).Realize (Fin.snoc a (c + ε * x))) :
    (isDiffAtForm (shiftScaleForm ψ)).Realize (Fin.snoc (Fin.snoc (Fin.snoc a c) ε) x) ∧
      derivTot (shiftScaleForm ψ) (Fin.snoc (Fin.snoc a c) ε) x =
        ε * derivTot ψ a (c + ε * x) := by
  let g {n : ℕ} : Fin k → Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc)
  let vc {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last k).castSucc.castSucc)
  let ve {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 1)).castSucc)
  let vx {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.last (k + 2)))
  let gace : Fin (k + 2) → Lr.Term (Fin (k + 3) ⊕ Fin 1) :=
    Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k + 3) ⊕ Fin 1)) ve
      (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k + 3) ⊕ Fin 1)) vc g)
  let tlin {n : ℕ} : Lr.Term (Fin (k + 3) ⊕ Fin n) :=
    reAddTerm rexpFunctionFamily vc (reMulTerm rexpFunctionFamily ve vx)
  let vd : Lr.Term (Fin (k + 3) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let χ : Lr.Formula (Fin (k + 3)) :=
    substLastFormula (isDiffAtForm ψ) g tlin ⟹
      (substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g tlin vd ⊓
        substLast2Formula (hasDerivAtForm (shiftScaleForm ψ)) gace vx
          (reMulTerm rexpFunctionFamily ve vd)).ex
  have hreal : ∀ z : Fin (k + 3) → ℝ, χ.Realize z := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_substLastFormula, realize_substLast2Formula,
      realize_reAddTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      real_funMap_add, real_funMap_mul, g, vc, ve, vx, tlin, vd, snoc1_0,
      realize_isDiffAtForm_real, realize_hasDerivAtForm_real, ← evalTot_eq_iff,
      evalTot_hasDerivAtForm_fun]
    intro hdiff
    let ar := fun i : Fin k ↦ z i.castSucc.castSucc.castSucc
    let cr := z (Fin.last k).castSucc.castSucc
    let er := z (Fin.last (k + 1)).castSucc
    let xr := z (Fin.last (k + 2))
    refine ⟨deriv (evalTot ψ ar) (cr + er * xr), derivTot_eq_deriv_real ψ ar hdiff, ?_⟩
    have hgace_r : (fun i : Fin (k + 2) ↦ (gace i).realize
        (Sum.elim z (Fin.snoc default (deriv (evalTot ψ ar) (cr + er * xr))))) =
        Fin.snoc (Fin.snoc ar cr) er := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [gace, ve, er]
      | cast j1 =>
        cases j1 using Fin.lastCases with
        | last => simp [gace, vc, cr]
        | cast i => simp [gace, g, ar]
    change HasDerivAt (evalTot (shiftScaleForm ψ) fun i : Fin (k + 2) ↦
        (gace i).realize (Sum.elim z (Fin.snoc default (deriv (evalTot ψ ar) (cr + er * xr)))))
      (er * deriv (evalTot ψ ar) (cr + er * xr)) xr
    rw [hgace_r]
    have hfun : evalTot (shiftScaleForm ψ) (Fin.snoc (Fin.snoc ar cr) er) =
        fun s ↦ evalTot ψ ar (cr + er * s) :=
      funext (evalTot_shiftScaleForm_real ψ ar cr er)
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ cr + er * s) er xr :=
      (((hasDerivAt_id xr).const_mul er).const_add cr).congr_deriv (mul_one er)
    have hcomp := (hdiff.hasDerivAt).comp xr hlin
    exact hcomp.congr_deriv (mul_comm _ _)
  have hP := realize_realExpansionFormula_of_real (F := rexpFunctionFamily)
    (M := RexpCarrier P) χ hreal (Fin.snoc (Fin.snoc (Fin.snoc a c) ε) x)
  rw [Formula.Realize] at hP
  simp only [χ, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_substLastFormula, realize_substLast2Formula,
    realize_reAddTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    rc_funMap_add, rc_funMap_mul, g, vc, ve, vx, tlin, vd, snoc1_0,
    Fin.snoc_last, Fin.snoc_castSucc, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at hP
  obtain ⟨d, rfl, hsc_d⟩ := hP hd
  have hgace_P : (fun i : Fin (k + 2) ↦ (gace i).realize
      (Sum.elim (Fin.snoc (Fin.snoc (Fin.snoc a c) ε) x)
        (Fin.snoc default (derivTot ψ (fun i ↦ a i) (c + ε * x))))) =
      Fin.snoc (Fin.snoc a c) ε := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [gace, ve]
    | cast j1 =>
      cases j1 using Fin.lastCases with
      | last => simp [gace, vc]
      | cast i => simp [gace, g]
  rw [hgace_P] at hsc_d
  exact ⟨(realize_isDiffAtForm_iff (shiftScaleForm ψ) _ x).mpr ⟨_, hsc_d⟩,
    derivTot_eq_of_hasDerivAtForm (shiftScaleForm ψ) _ x _ hsc_d⟩

/-- If `derivTot ψ (e ∘ a) t > 0` at `t ∉ range e`, then `derivTot ψ (e ∘ a) > 0` on an
`M`-open interval around `t`. -/
public theorem exists_MOpenInterval_derivTot_pos {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) {t : RexpCarrier K}
    (ht_not : t ∉ Set.range (rexpCarrierHom e))
    (hpos : 0 < derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) t) :
    ∃ I : Set (RexpCarrier K), IsMOpenInterval e I ∧ t ∈ I ∧
      ∀ s ∈ I, 0 < derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) s := by
  let g_t : Fin k → Lr.Term (Fin (k + 1) ⊕ Fin 1) := fun i ↦ Term.var (Sum.inl i.castSucc)
  let vx_t : Lr.Term (Fin (k + 1) ⊕ Fin 1) := Term.var (Sum.inl (Fin.last k))
  let vd_t : Lr.Term (Fin (k + 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let posDForm : Lr.Formula (Fin (k + 1)) :=
    (substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g_t vx_t vd_t ⊓
      reLtForm rexpFunctionFamily (reConstTerm rexpFunctionFamily 0) vd_t).ex
  obtain ⟨I, hI, htI, hconst⟩ := exists_MOpenInterval_const_of_not_mem_range e posDForm a ht_not
  refine ⟨I, hI, htI, fun s hs ↦ ?_⟩
  have h1 := (hconst s hs).mpr
  rw [Formula.Realize, Formula.Realize] at h1
  simp only [posDForm, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_substLast2Formula, realize_reLtForm, realize_reConstTerm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, rc_funMap_const, map_zero,
    rc_relMap_le, not_le, Fin.snoc_last, Fin.snoc_castSucc, g_t, vx_t, vd_t, snoc1_0,
    ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at h1
  obtain ⟨_, rfl, hlt⟩ := h1 ⟨derivTot ψ _ t, rfl, hpos⟩
  exact hlt

private lemma exists_MOpenInterval_derivTot_neg {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → RexpCarrier M) {t : RexpCarrier K}
    (ht_not : t ∉ Set.range (rexpCarrierHom e))
    (hneg : derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) t < 0) :
    ∃ I : Set (RexpCarrier K), IsMOpenInterval e I ∧ t ∈ I ∧
      ∀ s ∈ I, derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) s < 0 := by
  obtain ⟨I_d, hI_d, ht_d, hdiff⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiffAtForm ψ) (realize_isDiffAtForm_dense_real ψ) a ht_not
  have hneg_pos : 0 < derivTot (negFuncForm ψ) (fun i ↦ rexpCarrierHom e (a i)) t := by
    rw [(derivTot_negFuncForm_rc ψ _ (hdiff t ht_d)).2]; exact neg_pos.mpr hneg
  obtain ⟨I_p, hI_p, ht_p, hp⟩ := exists_MOpenInterval_derivTot_pos e (negFuncForm ψ) a ht_not
    hneg_pos
  refine ⟨I_d ∩ I_p, hI_d.inter hI_p ht_d ht_p, ⟨ht_d, ht_p⟩, fun s hs ↦ ?_⟩
  have h := hp s hs.2
  rw [(derivTot_negFuncForm_rc ψ _ (hdiff s hs.1)).2] at h
  linarith

/-- If `derivTot ψ (e ∘ a) t = 0` at `t ∉ range e`, then `derivTot ψ (e ∘ a) = 0` on an
`M`-open interval around `t`. -/
public theorem exists_MOpenInterval_derivTot_zero {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) {t : RexpCarrier K}
    (ht_not : t ∉ Set.range (rexpCarrierHom e))
    (hz : derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) t = 0) :
    ∃ I : Set (RexpCarrier K), IsMOpenInterval e I ∧ t ∈ I ∧
      ∀ s ∈ I, derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) s = 0 := by
  let g_t : Fin k → Lr.Term (Fin (k + 1) ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i.castSucc)
  let vx_t : Lr.Term (Fin (k + 1) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last k))
  let zeroDForm : Lr.Formula (Fin (k + 1)) :=
    substLast2Formula (totGraphForm (hasDerivAtForm ψ)) g_t vx_t
      (reConstTerm rexpFunctionFamily 0)
  obtain ⟨I, hI, htI, hconst⟩ :=
    exists_MOpenInterval_const_of_not_mem_range e zeroDForm a ht_not
  refine ⟨I, hI, htI, fun s hs ↦ ?_⟩
  have h1 := (hconst s hs).mpr
  rw [Formula.Realize, Formula.Realize] at h1
  simp only [zeroDForm, realize_substLast2Formula, realize_reConstTerm,
    Term.realize_var, Sum.elim_inl, rc_funMap_const, map_zero,
    Fin.snoc_last, Fin.snoc_castSucc, g_t, vx_t, ← evalTot_eq_iff,
    evalTot_hasDerivAtForm_fun] at h1
  exact h1 hz

private noncomputable def windowForallForm {k : ℕ}
    (body : Lr.Formula (Fin (1 + (k + 1)))) : Lr.Formula (Fin (1 + (k + 1))) :=
  let vR {n : ℕ} : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.castAdd (k + 1) (0 : Fin 1)))
  let va {n : ℕ} (i : Fin k) : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 i.castSucc))
  let vu {n : ℕ} : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 (Fin.last k)))
  let c0 : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 0) := reConstTerm rexpFunctionFamily 0
  let vs : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let args : Fin (1 + (k + 1)) → Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 1) :=
    Fin.append (fun _ : Fin 1 ↦ vR)
      (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 1)) vs va)
  reLtForm rexpFunctionFamily c0 vu ⊓
    ((reLtForm rexpFunctionFamily vu vs ⊓
      reLtForm rexpFunctionFamily vs (reMulTerm rexpFunctionFamily vR vu) ⟹
      BoundedFormula.unshiftFormula (body.subst args)).all)

private lemma realize_windowArgs {P : Type*} [Lr.Structure P] {k : ℕ}
    (R : P) (a : Fin k → P) (u s : P) :
    (fun j : Fin (1 + (k + 1)) ↦
      (Fin.append (fun _ : Fin 1 ↦ Term.var (Sum.inl (Fin.castAdd (k + 1) (0 : Fin 1))))
        (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 1))
          (Term.var (Sum.inr 0))
          (fun i : Fin k ↦ Term.var (Sum.inl (Fin.natAdd 1 i.castSucc)))) j).realize
        (Sum.elim (Fin.append ![R] (Fin.snoc a u)) (Fin.snoc default s))) =
      Fin.append ![R] (Fin.snoc a s) := by
  ext j
  cases j using Fin.addCases with
  | left i => fin_cases i; simp [Fin.append_left]
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    cases i using Fin.lastCases with
    | last => simp [snoc1_0]
    | cast r => simp

private lemma realize_windowForallForm_real {k : ℕ}
    (body : Lr.Formula (Fin (1 + (k + 1)))) (R : ℝ) (a : Fin k → ℝ) (u : ℝ) :
    (windowForallForm body).Realize (Fin.append ![R] (Fin.snoc a u)) ↔
      0 < u ∧ ∀ s ∈ Set.Ioo u (R * u), body.Realize (Fin.append ![R] (Fin.snoc a s)) := by
  rw [Formula.Realize, windowForallForm]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_unshiftFormula, realize_reLtForm,
    realize_reConstTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
    Fin.append_left, Fin.append_right, Fin.snoc_last, Matrix.cons_val_zero, snoc1_0, Set.mem_Ioo]
  refine and_congr Iff.rfl (forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_)
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change body.Realize _ ↔ _
  rw [realize_windowArgs]

private lemma realize_windowForallForm_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {k : ℕ} (body : Lr.Formula (Fin (1 + (k + 1)))) (R : RexpCarrier K)
    (a : Fin k → RexpCarrier K) (u : RexpCarrier K) :
    (windowForallForm body).Realize (Fin.append ![R] (Fin.snoc a u)) ↔
      0 < u ∧ ∀ s ∈ Set.Ioo u (R * u), body.Realize (Fin.append ![R] (Fin.snoc a s)) := by
  rw [Formula.Realize, windowForallForm]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_unshiftFormula, realize_reLtForm,
    realize_reConstTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    rc_funMap_const, rc_funMap_mul, map_zero, rc_relMap_le, not_le,
    Fin.append_left, Fin.append_right, Fin.snoc_last, Matrix.cons_val_zero, snoc1_0, Set.mem_Ioo]
  refine and_congr Iff.rfl (forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_)
  rw [Formula.Realize, BoundedFormula.realize_subst]
  change body.Realize _ ↔ _
  rw [realize_windowArgs]

private lemma exists_real_window_of_rc_point {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (body : Lr.Formula (Fin (1 + (k + 1)))) (a : Fin k → RexpCarrier M) {u : RexpCarrier K}
    (hu : 0 < u) (hval : valAbs u ∉ (valMap e).range)
    (hbody : ∀ R : ℝ, 4 < R →
      body.Realize (Fin.append ![rexpRealHom K R]
        (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u))) :
    ∀ R : ℝ, 4 < R → ∃ a' : Fin k → ℝ, ∃ u' : ℝ,
      (windowForallForm body).Realize (Fin.append ![R] (Fin.snoc a' u')) := by
  intro R hR
  have hu_not : u ∉ Set.range (rexpCarrierHom e) := by
    rintro ⟨m, rfl⟩
    exact hval ⟨valAbs m, valMap_valAbs e m⟩
  let bodyR : Lr.Formula (Fin (k + 1)) :=
    body.subst (Fin.append (fun _ : Fin 1 ↦ reConstTerm rexpFunctionFamily R)
      (fun j : Fin (k + 1) ↦ Term.var j))
  have hbodyR_iff : ∀ s : RexpCarrier K,
      bodyR.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) s) ↔
        body.Realize (Fin.append ![rexpRealHom K R]
          (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) s)) := fun s ↦ by
    dsimp only [bodyR]; rw [Formula.Realize, BoundedFormula.realize_subst]
    have hfn : (fun j : Fin (1 + (k + 1)) ↦
        (Fin.append (fun _ : Fin 1 ↦ reConstTerm rexpFunctionFamily R)
          (fun j' : Fin (k + 1) ↦ Term.var j') j).realize
          (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) s)) =
        Fin.append ![rexpRealHom K R] (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) s) := by
      ext j
      cases j using Fin.addCases with
      | left i => fin_cases i; simp [Fin.append_left, realize_reConstTerm, rc_funMap_const]
      | right i => simp [Fin.append_right]
    change body.Realize _ ↔ _
    rw [hfn]
  obtain ⟨I, hI, huI, hconst⟩ := exists_MOpenInterval_const_of_not_mem_range e bodyR a hu_not
  have hRuI : rexpRealHom K R * u ∈ I :=
    hI.mul_real_mem_of_not_mem_valMap_range hu huI hval (by linarith)
  have hwinK : (windowForallForm body).Realize
      (Fin.append ![rexpRealHom K R] (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u)) := by
    rw [realize_windowForallForm_rc]
    refine ⟨hu, fun s hs ↦
      (hbodyR_iff s).mp ((hconst s ?_).mpr ((hbodyR_iff u).mpr (hbody R hR)))⟩
    exact hI.ordConnected.out huI hRuI ⟨hs.1.le, hs.2.le⟩
  let subVars : Fin (1 + (k + 1)) → Lr.Term (Fin 1 ⊕ Fin (k + 1)) :=
    Fin.append (fun _ : Fin 1 ↦ Term.var (Sum.inl (0 : Fin 1)))
      (fun j : Fin (k + 1) ↦ Term.var (Sum.inr j))
  let Φex : Lr.Formula (Fin 1) :=
    exsFormula (BoundedFormula.unshiftFormula ((windowForallForm body).subst subVars))
  have hΦex_K : Φex.Realize (fun i : Fin 1 ↦ rexpRealHom K (![R] i)) := by
    rw [realize_exsFormula]
    refine ⟨Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u, ?_⟩
    rw [BoundedFormula.realize_unshiftFormula, Formula.Realize, BoundedFormula.realize_subst]
    have hfn : (fun j : Fin (1 + (k + 1)) ↦
        (subVars j).realize (Sum.elim (fun i : Fin 1 ↦ rexpRealHom K (![R] i))
          (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u))) =
        Fin.append ![rexpRealHom K R] (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u) := by
      ext j
      cases j using Fin.addCases with
      | left i => fin_cases i; simp [subVars, Fin.append_left]
      | right i => simp [subVars, Fin.append_right]
    change (windowForallForm body).Realize _
    rw [hfn]
    exact hwinK
  have hΦex_R := realize_real_of_rc Φex ![R] hΦex_K
  rw [realize_exsFormula] at hΦex_R
  obtain ⟨w, hw⟩ := hΦex_R
  rw [BoundedFormula.realize_unshiftFormula, Formula.Realize, BoundedFormula.realize_subst] at hw
  have hfnR : (fun j : Fin (1 + (k + 1)) ↦
      (subVars j).realize (Sum.elim ![R] w)) =
      Fin.append ![R] (Fin.snoc (Fin.init w) (w (Fin.last k))) := by
    ext j
    cases j using Fin.addCases with
    | left i => fin_cases i; simp [subVars, Fin.append_left]
    | right i => simp [subVars, Fin.append_right, Fin.snoc_init_self]
  change (windowForallForm body).Realize _ at hw
  rw [hfnR] at hw
  exact ⟨Fin.init w, w (Fin.last k), hw⟩

private noncomputable def evalPairVal (mode : Option Bool) (y₁ y₂ : ℝ) : ℝ :=
  match mode with
  | none => y₂ - y₁
  | some false => y₂ / y₁
  | some true => y₁ / y₂

private lemma exists_eventuallyDefinable_evalPair {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (Φ : Lr.Formula (Fin (1 + (k + 1))))
    (mode : Option Bool)
    (hex : ∀ R : ℝ, 4 < R → ∃ a' : Fin k → ℝ, ∃ u' : ℝ,
      Φ.Realize (Fin.append ![R] (Fin.snoc a' u')))
    (hne : ∀ R : ℝ, 4 < R → ∀ (a' : Fin k → ℝ) (u' : ℝ),
      Φ.Realize (Fin.append ![R] (Fin.snoc a' u')) →
      (mode = some false → evalTot ψ a' (2 * u') ≠ 0) ∧
      (mode = some true → evalTot ψ a' ((R / 2) * u') ≠ 0)) :
    ∃ H : ℝ → ℝ, rexpOMinimalStructure.IsEventuallyDefinableFun H ∧
      ∀ R : ℝ, 4 < R → ∃ a' : Fin k → ℝ, ∃ u' : ℝ,
        Φ.Realize (Fin.append ![R] (Fin.snoc a' u')) ∧
        H R = evalPairVal mode (evalTot ψ a' (2 * u')) (evalTot ψ a' ((R / 2) * u')) := by
  have _ : ℝ ⊨ realExpansionTheory rexpFunctionFamily := by
    rw [realExpansionTheory_def]; infer_instance
  have huniq : ∀ R : ℝ, 4 < R →
      ∃! w : Fin (k + 1) → ℝ,
        (chooseTupleFormula Φ).Realize (Fin.append ![R] w) := fun R hR ↦ by
    obtain ⟨a', u', h⟩ := hex R hR
    exact chooseTupleFormula_exists_unique (P := ℝ) (k := 1) (m := k + 1) Φ ![R]
      ⟨Fin.snoc a' u', h⟩
  have hex1 : ∀ R : ℝ, 4 < R →
      ∃ w : Fin (k + 1) → ℝ,
        (chooseTupleFormula Φ).Realize (Fin.append ![R] w) := fun R hR ↦
    let ⟨w, hw, _⟩ := huniq R hR; ⟨w, hw⟩
  let wOf : ℝ → Fin (k + 1) → ℝ := fun R ↦
    if hR : 4 < R then (hex1 R hR).choose else 0
  have hwOf_spec : ∀ R : ℝ, 4 < R →
      (chooseTupleFormula Φ).Realize (Fin.append ![R] (wOf R)) := fun R hR ↦ by
    simp only [wOf, hR, ↓reduceDIte]
    exact (hex1 R hR).choose_spec
  have hwOf_uniq : ∀ R : ℝ, 4 < R → ∀ w : Fin (k + 1) → ℝ,
      (chooseTupleFormula Φ).Realize (Fin.append ![R] w) → w = wOf R := fun R hR w hw ↦ by
    obtain ⟨w0, _, hu0⟩ := huniq R hR
    exact (hu0 w hw).trans (hu0 (wOf R) (hwOf_spec R hR)).symm
  let H : ℝ → ℝ := fun R ↦
    evalPairVal mode (evalTot ψ (Fin.init (wOf R)) (2 * wOf R (Fin.last k)))
      (evalTot ψ (Fin.init (wOf R)) ((R / 2) * wOf R (Fin.last k)))
  let vR : Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := Term.var (Sum.inl 0)
  let vy : Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := Term.var (Sum.inl 1)
  let vw : Fin (k + 1) → Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) :=
    fun j ↦ Term.var (Sum.inr (Fin.castAdd 2 j))
  let va : Fin k → Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := fun i ↦ vw i.castSucc
  let vu : Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := vw (Fin.last k)
  let vy1 : Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := Term.var (Sum.inr (Fin.natAdd (k + 1) 0))
  let vy2 : Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := Term.var (Sum.inr (Fin.natAdd (k + 1) 1))
  let c2 : Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := reConstTerm rexpFunctionFamily 2
  let ch : Lr.Term (Fin 2 ⊕ Fin ((k + 1) + 2)) := reConstTerm rexpFunctionFamily (2⁻¹ : ℝ)
  let eqForm : Lr.BoundedFormula (Fin 2) ((k + 1) + 2) :=
    match mode with
    | none => vy.bdEqual (reDiffTerm vy2 vy1)
    | some false => (reMulTerm rexpFunctionFamily vy vy1).bdEqual vy2
    | some true => (reMulTerm rexpFunctionFamily vy vy2).bdEqual vy1
  let body : Lr.BoundedFormula (Fin 2) ((k + 1) + 2) :=
    BoundedFormula.unshiftFormula
      ((chooseTupleFormula Φ).subst (Fin.append (fun _ : Fin 1 ↦ vR) vw)) ⊓
    substLast2Formula (totGraphForm ψ) va (reMulTerm rexpFunctionFamily c2 vu) vy1 ⊓
    substLast2Formula (totGraphForm ψ) va
      (reMulTerm rexpFunctionFamily (reMulTerm rexpFunctionFamily ch vR) vu) vy2 ⊓
    eqForm
  let χH : Lr.Formula (Fin 2) := exsFormula body
  have hH_def : rexpOMinimalStructure.IsEventuallyDefinableFun H := by
    refine isEventuallyDefinableFun_of_rexpFormula 4 χH fun R y hR ↦ ?_
    rw [show χH = exsFormula body from rfl, realize_exsFormula]
    have hΦ_w : Φ.Realize
        (Fin.append ![R] (Fin.snoc (Fin.init (wOf R)) (wOf R (Fin.last k)))) := by
      rw [Fin.snoc_init_self]
      exact chooseTupleFormula_sound (P := ℝ) (k := 1) (m := k + 1) Φ ![R] (wOf R)
        (hwOf_spec R hR)
    have hne_w := hne R hR (Fin.init (wOf R)) (wOf R (Fin.last k)) hΦ_w
    constructor
    · rintro ⟨ys, hys⟩
      simp only [body, BoundedFormula.realize_inf, BoundedFormula.realize_unshiftFormula,
        realize_substLast2Formula, realize_reMulTerm,
        realize_reConstTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        real_funMap_const, real_funMap_mul, Matrix.cons_val_zero,
        vR, vw, va, vu, vy1, vy2, c2, ch, ← evalTot_eq_iff] at hys
      let w : Fin (k + 1) → ℝ := fun j ↦ ys (Fin.castAdd 2 j)
      have hfn : (fun j : Fin (1 + (k + 1)) ↦
          (Fin.append (fun _ : Fin 1 ↦ vR) vw j).realize (Sum.elim ![R, y] ys)) =
          Fin.append ![R] w := by
        ext j
        cases j using Fin.addCases with
        | left i => fin_cases i; simp [vR, Fin.append_left]
        | right i => simp [vw, Fin.append_right, w]
      have hw_real : (chooseTupleFormula Φ).Realize (Fin.append ![R] w) := by
        have h1 := hys.1.1.1
        rw [Formula.Realize, BoundedFormula.realize_subst] at h1
        change (chooseTupleFormula Φ).Realize _ at h1
        rwa [hfn] at h1
      have hw_eq : w = wOf R := hwOf_uniq R hR w hw_real
      have hinit : (fun i : Fin k ↦ ys (Fin.castAdd 2 i.castSucc)) = Fin.init (wOf R) := by
        ext i; change w i.castSucc = wOf R i.castSucc; rw [hw_eq]
      have hlast : ys (Fin.castAdd 2 (Fin.last k)) = wOf R (Fin.last k) := by
        change w (Fin.last k) = wOf R (Fin.last k); rw [hw_eq]
      have hy1 : evalTot ψ (Fin.init (wOf R)) (2 * wOf R (Fin.last k)) =
          ys (Fin.natAdd (k + 1) 0) := by
        simpa only [hinit, hlast] using hys.1.1.2
      have hy2 : evalTot ψ (Fin.init (wOf R)) ((R / 2) * wOf R (Fin.last k)) =
          ys (Fin.natAdd (k + 1) 1) := by
        have hr2 : (2 : ℝ)⁻¹ * R = R / 2 := by ring
        simpa only [hinit, hlast, hr2] using hys.1.2
      have heq := hys.2
      cases mode with
      | none =>
        simp only [eqForm, BoundedFormula.realize_bdEqual, realize_reDiffTerm_real,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, vy, vy1, vy2] at heq
        dsimp only [H, evalPairVal]
        rw [hy1, hy2, heq]
      | some fl =>
        cases fl with
        | false =>
          simp only [eqForm, BoundedFormula.realize_bdEqual, realize_reMulTerm, Term.realize_var,
            Sum.elim_inl, Sum.elim_inr, real_funMap_mul, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, vy, vy1, vy2] at heq
          dsimp only [H, evalPairVal]
          rw [hy1, hy2]
          exact (eq_div_iff (hy1 ▸ hne_w.1 rfl)).mpr heq
        | true =>
          simp only [eqForm, BoundedFormula.realize_bdEqual, realize_reMulTerm, Term.realize_var,
            Sum.elim_inl, Sum.elim_inr, real_funMap_mul, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, vy, vy1, vy2] at heq
          dsimp only [H, evalPairVal]
          rw [hy1, hy2]
          exact (eq_div_iff (hy2 ▸ hne_w.2 rfl)).mpr heq
    · rintro rfl
      let y1 := evalTot ψ (Fin.init (wOf R)) (2 * wOf R (Fin.last k))
      let y2 := evalTot ψ (Fin.init (wOf R)) ((R / 2) * wOf R (Fin.last k))
      refine ⟨Fin.append (wOf R) ![y1, y2], ?_⟩
      simp only [body, BoundedFormula.realize_inf, BoundedFormula.realize_unshiftFormula,
        realize_substLast2Formula, realize_reMulTerm,
        realize_reConstTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        real_funMap_const, real_funMap_mul, Matrix.cons_val_zero,
        Fin.append_left, Fin.append_right,
        vR, vw, va, vu, vy1, vy2, c2, ch, ← evalTot_eq_iff]
      have hfn : (fun j : Fin (1 + (k + 1)) ↦
          (Fin.append (fun _ : Fin 1 ↦ vR) vw j).realize
            (Sum.elim ![R, H R] (Fin.append (wOf R) ![y1, y2]))) =
          Fin.append ![R] (wOf R) := by
        ext j
        cases j using Fin.addCases with
        | left i => fin_cases i; simp [vR, Fin.append_left]
        | right i => simp [vw, Fin.append_right, Fin.append_left]
      have h2 : evalTot ψ (fun i : Fin k ↦ wOf R i.castSucc) (2 * wOf R (Fin.last k)) = y1 := rfl
      have h3 : evalTot ψ (fun i : Fin k ↦ wOf R i.castSucc)
          ((2 : ℝ)⁻¹ * R * wOf R (Fin.last k)) = y2 := by
        have hr2 : (2 : ℝ)⁻¹ * R = R / 2 := by ring
        rw [hr2]; rfl
      refine ⟨⟨⟨?_, h2⟩, h3⟩, ?_⟩
      · rw [Formula.Realize, BoundedFormula.realize_subst]
        change (chooseTupleFormula Φ).Realize
          (fun j : Fin (1 + (k + 1)) ↦
            (Fin.append (fun _ : Fin 1 ↦ vR) vw j).realize
              (Sum.elim ![R, H R] (Fin.append (wOf R) ![y1, y2])))
        rw [hfn]; exact hwOf_spec R hR
      cases mode with
      | none =>
        simp only [eqForm, BoundedFormula.realize_bdEqual, realize_reDiffTerm_real,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.append_right,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, vy, vy1, vy2]
        rfl
      | some fl =>
        cases fl with
        | false =>
          simp only [eqForm, BoundedFormula.realize_bdEqual, realize_reMulTerm, Term.realize_var,
            Sum.elim_inl, Sum.elim_inr, real_funMap_mul, Fin.append_right,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, vy, vy1, vy2]
          exact div_mul_cancel₀ y2 (hne_w.1 rfl)
        | true =>
          simp only [eqForm, BoundedFormula.realize_bdEqual, realize_reMulTerm, Term.realize_var,
            Sum.elim_inl, Sum.elim_inr, real_funMap_mul, Fin.append_right,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, vy, vy1, vy2]
          exact div_mul_cancel₀ y1 (hne_w.2 rfl)
  refine ⟨H, hH_def, fun R hR ↦ ⟨Fin.init (wOf R), wOf R (Fin.last k), ?_, rfl⟩⟩
  rw [Fin.snoc_init_self]
  exact chooseTupleFormula_sound (P := ℝ) (k := 1) (m := k + 1) Φ ![R] (wOf R) (hwOf_spec R hR)

/-! ### Section 3: Logarithmic Derivative Finiteness, Rationality, and Step 2 -/

/-- If `u > 0` has `valAbs u ∉ (valMap e).range` and `f u > 0`, then the logarithmic derivative
`u * f'(u) / f(u)` is finite. -/
public theorem isFinite_logDeriv_of_not_mem_valMap_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) {u : RexpCarrier K}
    (hu : 0 < u) (hval : valAbs u ∉ (valMap e).range)
    (hf_pos : 0 < evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) :
    isFinite (u * derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) u /
      evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) := by
  have hu_not : u ∉ Set.range (rexpCarrierHom e) := by
    rintro ⟨m, rfl⟩; exact hval ⟨valAbs m, valMap_valAbs e m⟩
  obtain ⟨I_d, _, hu_d, hdiff_d⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiffAtForm ψ) (realize_isDiffAtForm_dense_real ψ) a hu_not
  have hdiff_u : (isDiffAtForm ψ).Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u) :=
    hdiff_d u hu_d
  by_contra hnotfin
  let L := u * derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) u /
    evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u
  have hgt_all : ∀ R : ℝ, 4 < R → rexpRealHom K R < |L| := fun R _ ↦ by
    by_contra hle
    exact hnotfin (isFinite_iff_exists_real.mpr ⟨R, not_lt.mp hle⟩)
  let vR {n : ℕ} : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.castAdd (k + 1) (0 : Fin 1)))
  let va {n : ℕ} (i : Fin k) : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 i.castSucc))
  let vs {n : ℕ} : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 (Fin.last k)))
  let c0 : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := reConstTerm rexpFunctionFamily 0
  let vy : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let vd : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let mkBody (negSide : Bool) : Lr.Formula (Fin (1 + (k + 1))) :=
    substLastFormula (isDiffAtForm ψ) va vs ⊓
    ((substLast2Formula (totGraphForm ψ) va vs vy ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) va vs vd ⊓
      reLtForm rexpFunctionFamily c0 vy ⊓
      if negSide then
        reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily vs vd)
          (reMulTerm rexpFunctionFamily (reNegTerm vR) vy)
      else
        reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily vR vy)
          (reMulTerm rexpFunctionFamily vs vd)).ex).ex
  have hunpack : ∀ (negSide : Bool) (R : ℝ) (a' : Fin k → ℝ) (u' : ℝ),
      (windowForallForm (mkBody negSide)).Realize (Fin.append ![R] (Fin.snoc a' u')) →
      0 < u' ∧
        (∀ s ∈ Set.Ioo u' (R * u'), DifferentiableAt ℝ (evalTot ψ a') s) ∧
        (∀ s ∈ Set.Ioo u' (R * u'), 0 < evalTot ψ a' s) ∧
        (∀ s ∈ Set.Ioo u' (R * u'),
          if negSide then s * deriv (evalTot ψ a') s ≤ (-R) * evalTot ψ a' s
          else R * evalTot ψ a' s ≤ s * deriv (evalTot ψ a') s) := by
    intro negSide R a' u' hwin
    rw [realize_windowForallForm_real] at hwin
    have hpt : ∀ s ∈ Set.Ioo u' (R * u'),
        DifferentiableAt ℝ (evalTot ψ a') s ∧ 0 < evalTot ψ a' s ∧
        (if negSide then s * deriv (evalTot ψ a') s < (-R) * evalTot ψ a' s
         else R * evalTot ψ a' s < s * deriv (evalTot ψ a') s) := fun s hs ↦ by
      have h := hwin.2 s hs
      cases negSide <;>
      · rw [Formula.Realize] at h
        simp only [mkBody, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_inf,
          BoundedFormula.realize_ex, realize_substLastFormula, realize_substLast2Formula,
          realize_reLtForm, realize_reConstTerm, realize_reMulTerm, realize_reNegTerm_real,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr,
          real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
          Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
          Matrix.cons_val_zero, vR, va, vs, c0, vy, vd, snoc2_0, snoc2_1,
          realize_isDiffAtForm_real, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at h
        obtain ⟨hd, _, _, ⟨⟨⟨rfl, rfl⟩, hp⟩, hlt⟩⟩ := h
        rw [derivTot_eq_deriv_real ψ a' hd] at hlt
        exact ⟨hd, hp, hlt⟩
    refine ⟨hwin.1, fun s hs ↦ (hpt s hs).1, fun s hs ↦ (hpt s hs).2.1, fun s hs ↦ ?_⟩
    cases negSide <;> exact (hpt s hs).2.2.le
  rcases le_total 0 L with hL_nn | hL_np
  · have hbody_K : ∀ R : ℝ, 4 < R →
        (mkBody false).Realize (Fin.append ![rexpRealHom K R]
          (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u)) := fun R hR ↦ by
      rw [Formula.Realize]
      simp only [mkBody, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_inf,
        BoundedFormula.realize_ex, realize_substLastFormula, realize_substLast2Formula,
        realize_reLtForm, realize_reConstTerm, realize_reMulTerm,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        rc_funMap_const, rc_funMap_mul, map_zero, rc_relMap_le, not_le,
        Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
        Matrix.cons_val_zero, vR, va, vs, c0, vy, vd, snoc2_0, snoc2_1,
        ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
      refine ⟨hdiff_u, evalTot ψ _ u, derivTot ψ _ u, ⟨⟨⟨rfl, rfl⟩, hf_pos⟩, ?_⟩⟩
      have hgt := hgt_all R hR
      rw [abs_of_nonneg hL_nn] at hgt
      exact (lt_div_iff₀ hf_pos).mp hgt
    have hex_R := exists_real_window_of_rc_point e (mkBody false) a hu hval hbody_K
    obtain ⟨H, hH_def, hH_spec⟩ := exists_eventuallyDefinable_evalPair ψ
      (windowForallForm (mkBody false)) (some false) hex_R fun R hR a' u' hwin ↦ by
        obtain ⟨hu', _, hpos', _⟩ := hunpack false R a' u' hwin
        exact ⟨fun _ ↦ (hpos' (2 * u') ⟨by linarith, by nlinarith⟩).ne',
          fun h ↦ by cases h⟩
    refine not_eventuallyDefinable_of_ge_rpow_self hH_def fun R hR ↦ ?_
    obtain ⟨a', u', hwin, hHR⟩ := hH_spec R hR
    obtain ⟨hu', hd', hp', hge'⟩ := hunpack false R a' u' hwin
    rw [hHR]
    exact real_ratio_ge_rpow_of_logDeriv_ge hu' hR hd' hp' hge'
  · have hbody_K : ∀ R : ℝ, 4 < R →
        (mkBody true).Realize (Fin.append ![rexpRealHom K R]
          (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u)) := fun R hR ↦ by
      rw [Formula.Realize]
      simp only [mkBody, ↓reduceIte, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
        realize_substLastFormula, realize_substLast2Formula, realize_reLtForm,
        realize_reConstTerm, realize_reMulTerm, realize_reNegTerm_rc,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        rc_funMap_const, rc_funMap_mul, map_zero, rc_relMap_le, not_le,
        Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
        Matrix.cons_val_zero, vR, va, vs, c0, vy, vd, snoc2_0, snoc2_1,
        ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
      refine ⟨hdiff_u, evalTot ψ _ u, derivTot ψ _ u, ⟨⟨⟨rfl, rfl⟩, hf_pos⟩, ?_⟩⟩
      have hgt := hgt_all R hR
      rw [abs_of_nonpos hL_np] at hgt
      exact (div_lt_iff₀ hf_pos).mp (by linarith : L < -(rexpRealHom K R))
    have hex_R := exists_real_window_of_rc_point e (mkBody true) a hu hval hbody_K
    obtain ⟨H, hH_def, hH_spec⟩ := exists_eventuallyDefinable_evalPair ψ
      (windowForallForm (mkBody true)) (some true) hex_R fun R hR a' u' hwin ↦ by
        obtain ⟨hu', _, hpos', _⟩ := hunpack true R a' u' hwin
        exact ⟨fun h ↦ by simp at h,
          fun _ ↦ (hpos' ((R / 2) * u') ⟨by nlinarith, by nlinarith⟩).ne'⟩
    refine not_eventuallyDefinable_of_ge_rpow_self hH_def fun R hR ↦ ?_
    obtain ⟨a', u', hwin, hHR⟩ := hH_spec R hR
    obtain ⟨hu', hd', hp', hle'⟩ := hunpack true R a' u' hwin
    have hratio := real_ratio_le_rpow_of_logDeriv_le hu' hR hd' hp' hle'
    have hfa : 0 < evalTot ψ a' (2 * u') := hp' (2 * u') ⟨by linarith, by nlinarith⟩
    have hfb : 0 < evalTot ψ a' ((R / 2) * u') :=
      hp' ((R / 2) * u') ⟨by nlinarith, by nlinarith⟩
    rw [hHR]
    dsimp only [evalPairVal]
    rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ R / 4)] at hratio
    have hinv := inv_anti₀ (div_pos hfb hfa) hratio
    rwa [inv_inv, inv_div] at hinv

private lemma exists_rat_st_logDeriv_of_not_mem_valMap_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : Lr.Formula (Fin (k + 2))) (a : Fin k → RexpCarrier M) {u : RexpCarrier K}
    (hu : 0 < u) (hval : valAbs u ∉ (valMap e).range)
    (hf_pos : 0 < evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) :
    ∃ q : ℚ,
      (q : ℝ) = st (u * derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) u /
        evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) := by
  have hfin := isFinite_logDeriv_of_not_mem_valMap_range e ψ a hu hval hf_pos
  have hu_not : u ∉ Set.range (rexpCarrierHom e) := by
    rintro ⟨m, rfl⟩; exact hval ⟨valAbs m, valMap_valAbs e m⟩
  obtain ⟨I_d, _, hu_d, hdiff_d⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiffAtForm ψ) (realize_isDiffAtForm_dense_real ψ) a hu_not
  have hdiff_u : (isDiffAtForm ψ).Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u) :=
    hdiff_d u hu_d
  let L := u * derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) u /
    evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u
  let r : ℝ := st L
  have hinf : isInfinitesimal (L - rexpRealHom K r) := isInfinitesimal_sub_st hfin
  let vR {n : ℕ} : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.castAdd (k + 1) (0 : Fin 1)))
  let va {n : ℕ} (i : Fin k) : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 i.castSucc))
  let vs {n : ℕ} : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 (Fin.last k)))
  let c0 : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := reConstTerm rexpFunctionFamily 0
  let c1 : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := reConstTerm rexpFunctionFamily 1
  let cr : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := reConstTerm rexpFunctionFamily r
  let vy : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let vd : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let rR : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) := reMulTerm rexpFunctionFamily cr vR
  let lhs : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) :=
    reMulTerm rexpFunctionFamily (reDiffTerm rR c1) vy
  let mid : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) :=
    reMulTerm rexpFunctionFamily vR (reMulTerm rexpFunctionFamily vs vd)
  let rhs : Lr.Term (Fin (1 + (k + 1)) ⊕ Fin 2) :=
    reMulTerm rexpFunctionFamily (reAddTerm rexpFunctionFamily rR c1) vy
  let body : Lr.Formula (Fin (1 + (k + 1))) :=
    substLastFormula (isDiffAtForm ψ) va vs ⊓
    ((substLast2Formula (totGraphForm ψ) va vs vy ⊓
      substLast2Formula (totGraphForm (hasDerivAtForm ψ)) va vs vd ⊓
      reLtForm rexpFunctionFamily c0 vy ⊓
      reLtForm rexpFunctionFamily lhs mid ⊓
      reLtForm rexpFunctionFamily mid rhs).ex).ex
  have hbody_K : ∀ R : ℝ, 4 < R →
      body.Realize (Fin.append ![rexpRealHom K R]
        (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u)) := fun R hR ↦ by
    rw [Formula.Realize]
    simp only [body, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      realize_substLastFormula, realize_substLast2Formula, realize_reLtForm,
      realize_reConstTerm, realize_reMulTerm, realize_reAddTerm, realize_reDiffTerm_rc,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      rc_funMap_const, rc_funMap_mul, rc_funMap_add, map_zero, map_one, rc_relMap_le, not_le,
      Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
      Matrix.cons_val_zero, vR, va, vs, c0, c1, cr, vy, vd, rR, lhs, mid, rhs, snoc2_0, snoc2_1,
      ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
    have hlt_inv := (isInfinitesimal_iff_forall_pos_real.mp hinf) (1 / R) (by positivity)
    rw [abs_lt] at hlt_inv
    have hRK_pos : (0 : RexpCarrier K) < rexpRealHom K R := by
      simpa only [map_zero] using rexpRealHom_strictMono K (by linarith : (0 : ℝ) < R)
    have hRf_pos : 0 < rexpRealHom K R * evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u :=
      mul_pos hRK_pos hf_pos
    have hRinv : rexpRealHom K (1 / R) * rexpRealHom K R = 1 := by
      rw [← map_mul, one_div_mul_cancel (by linarith : R ≠ 0), map_one]
    have hLmul : L * (rexpRealHom K R * evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) =
        rexpRealHom K R * (u * derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) := by
      dsimp only [L]; field_simp [hf_pos.ne']
    have hloK : (rexpRealHom K r * rexpRealHom K R - 1) *
        evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u <
        rexpRealHom K R * (u * derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) := by
      have h2 := mul_lt_mul_of_pos_right (by linarith [hlt_inv.1] :
        rexpRealHom K r - rexpRealHom K (1 / R) < L) hRf_pos
      rw [hLmul] at h2
      have hrew : (rexpRealHom K r - rexpRealHom K (1 / R)) *
          (rexpRealHom K R * evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) =
          (rexpRealHom K r * rexpRealHom K R - 1) *
            evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u := by
        linear_combination -(evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) * hRinv
      rwa [hrew] at h2
    have hhiK : rexpRealHom K R * (u * derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) <
        (rexpRealHom K r * rexpRealHom K R + 1) *
          evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u := by
      have h2 := mul_lt_mul_of_pos_right (by linarith [hlt_inv.2] :
        L < rexpRealHom K r + rexpRealHom K (1 / R)) hRf_pos
      rw [hLmul] at h2
      have hrew : (rexpRealHom K r + rexpRealHom K (1 / R)) *
          (rexpRealHom K R * evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) =
          (rexpRealHom K r * rexpRealHom K R + 1) *
            evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u := by
        linear_combination (evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) * hRinv
      rwa [hrew] at h2
    exact ⟨hdiff_u, evalTot ψ _ u, derivTot ψ _ u,
      ⟨⟨⟨⟨rfl, rfl⟩, hf_pos⟩, hloK⟩, hhiK⟩⟩
  have hex_R := exists_real_window_of_rc_point e body a hu hval hbody_K
  have hunpack : ∀ R : ℝ, 4 < R → ∀ (a' : Fin k → ℝ) (u' : ℝ),
      (windowForallForm body).Realize (Fin.append ![R] (Fin.snoc a' u')) →
      0 < u' ∧
        (∀ s ∈ Set.Ioo u' (R * u'), DifferentiableAt ℝ (evalTot ψ a') s) ∧
        (∀ s ∈ Set.Ioo u' (R * u'), 0 < evalTot ψ a' s) ∧
        (∀ s ∈ Set.Ioo u' (R * u'),
          (r - 1 / R) * evalTot ψ a' s ≤ s * deriv (evalTot ψ a') s) ∧
        (∀ s ∈ Set.Ioo u' (R * u'),
          s * deriv (evalTot ψ a') s ≤ (r + 1 / R) * evalTot ψ a' s) := by
    intro R hR a' u' hwin
    rw [realize_windowForallForm_real] at hwin
    have hbody_s : ∀ s ∈ Set.Ioo u' (R * u'),
        DifferentiableAt ℝ (evalTot ψ a') s ∧ 0 < evalTot ψ a' s ∧
        (r * R - 1) * evalTot ψ a' s < R * (s * deriv (evalTot ψ a') s) ∧
        R * (s * deriv (evalTot ψ a') s) < (r * R + 1) * evalTot ψ a' s := fun s hs ↦ by
      have h := hwin.2 s hs
      rw [Formula.Realize] at h
      simp only [body, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
        realize_substLastFormula, realize_substLast2Formula, realize_reLtForm,
        realize_reConstTerm, realize_reMulTerm, realize_reAddTerm, realize_reDiffTerm_real,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        real_funMap_const, real_funMap_mul, real_funMap_add, real_relMap_le, not_le,
        Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
        Matrix.cons_val_zero, vR, va, vs, c0, c1, cr, vy, vd, rR, lhs, mid, rhs, snoc2_0, snoc2_1,
        realize_isDiffAtForm_real, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at h
      obtain ⟨hd, _, _, ⟨⟨⟨⟨rfl, rfl⟩, hp⟩, h1⟩, h2⟩⟩ := h
      rw [derivTot_eq_deriv_real ψ a' hd] at h1 h2
      exact ⟨hd, hp, h1, h2⟩
    have hR_pos : 0 < R := by linarith
    refine ⟨hwin.1, fun s hs ↦ (hbody_s s hs).1, fun s hs ↦ (hbody_s s hs).2.1,
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have h1 := (hbody_s s hs).2.2.1
      have hrew : (r - 1 / R) * evalTot ψ a' s = ((r * R - 1) * evalTot ψ a' s) / R := by
        field_simp [hR_pos.ne']
      rw [hrew, div_le_iff₀ hR_pos]; linarith
    · have h2 := (hbody_s s hs).2.2.2
      have hrew : (r + 1 / R) * evalTot ψ a' s = ((r * R + 1) * evalTot ψ a' s) / R := by
        field_simp [hR_pos.ne']
      rw [hrew, le_div_iff₀ hR_pos]; linarith
  obtain ⟨H, hH_def, hH_spec⟩ := exists_eventuallyDefinable_evalPair ψ (windowForallForm body)
    (some false) hex_R fun R hR a' u' hwin ↦ by
      obtain ⟨hu', _, hpos', _, _⟩ := hunpack R hR a' u' hwin
      exact ⟨fun _ ↦ (hpos' (2 * u') ⟨by linarith, by nlinarith⟩).ne',
        fun h ↦ by cases h⟩
  refine rat_of_eventuallyDefinable_rpow_pinch hH_def (fun R hR ↦ ?_) (fun R hR ↦ ?_)
  · obtain ⟨a', u', hwin, hHR⟩ := hH_spec R hR
    obtain ⟨hu', hd', hp', hlo', _⟩ := hunpack R hR a' u' hwin
    rw [hHR]; exact real_ratio_ge_rpow_of_logDeriv_ge hu' hR hd' hp' hlo'
  · obtain ⟨a', u', hwin, hHR⟩ := hH_spec R hR
    obtain ⟨hu', hd', hp', _, hhi'⟩ := hunpack R hR a' u' hwin
    rw [hHR]; exact real_ratio_le_rpow_of_logDeriv_le hu' hR hd' hp' hhi'

/-- Positive-value case of the valuation property along a new value `u > 0`, returning both the
rational standard part `q = st (u * f'(u) / f(u))` and `valAbs (f u) - q • valAbs u ∈ Γ_M`. -/
public theorem valuation_property_pos_of_not_mem_valMap_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) {u : RexpCarrier K}
    (hu : 0 < u) (hval : valAbs u ∉ (valMap e).range)
    (hf_pos : 0 < evalTot φ (fun i ↦ rexpCarrierHom e (a i)) u) :
    ∃ q : ℚ,
      (q : ℝ) = st (u * derivTot φ (fun i ↦ rexpCarrierHom e (a i)) u /
        evalTot φ (fun i ↦ rexpCarrierHom e (a i)) u) ∧
      valAbs (evalTot φ (fun i ↦ rexpCarrierHom e (a i)) u) -
        q • valAbs u ∈ (valMap e).range := by
  have hu_not : u ∉ Set.range (rexpCarrierHom e) := by
    rintro ⟨m, rfl⟩; exact hval ⟨valAbs m, valMap_valAbs e m⟩
  have hfin := isFinite_logDeriv_of_not_mem_valMap_range e φ a hu hval hf_pos
  obtain ⟨q, hq⟩ := exists_rat_st_logDeriv_of_not_mem_valMap_range e φ a hu hval hf_pos
  refine ⟨q, hq, ?_⟩
  let d : ℕ := q.den
  let n : ℤ := q.num
  let ψW : Lr.Formula (Fin (k + 2)) := powDivForm φ d n
  have hW_u : evalTot ψW (fun i ↦ rexpCarrierHom e (a i)) u =
      (evalTot φ (fun i ↦ rexpCarrierHom e (a i)) u) ^ d / u ^ n :=
    evalTot_powDivForm_rc φ d n (fun i ↦ rexpCarrierHom e (a i)) hu
  have hW_pos : 0 < evalTot ψW (fun i ↦ rexpCarrierHom e (a i)) u := by
    rw [hW_u]; exact div_pos (pow_pos hf_pos d) (zpow_pos hu n)
  have hval_W : valAbs (evalTot ψW (fun i ↦ rexpCarrierHom e (a i)) u) =
      (d : ℚ) • (valAbs (evalTot φ (fun i ↦ rexpCarrierHom e (a i)) u) -
        q • valAbs u) := by
    rw [hW_u, valAbs_div (pow_pos hf_pos d).ne' (zpow_pos hu n).ne',
      valAbs_pow hf_pos.ne' d, valAbs_zpow hu.ne' n]
    have hdn : (d : ℚ) * q = (n : ℚ) := by
      dsimp only [d, n]; rw [mul_comm]; exact Rat.mul_den_eq_num q
    rw [smul_sub, smul_smul, hdn]
    simp only [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
  suffices hW_mem :
      valAbs (evalTot ψW (fun i ↦ rexpCarrierHom e (a i)) u) ∈ (valMap e).range by
    rw [hval_W] at hW_mem
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hsmul := (valMap e).range.smul_mem (d : ℚ)⁻¹ hW_mem
    rwa [inv_smul_smul₀ hd_ne] at hsmul
  by_contra hW_not
  obtain ⟨I_df, _, hu_df, hdiff_f⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiffAtForm φ) (realize_isDiffAtForm_dense_real φ) a hu_not
  have hW_deriv := derivTot_powDivForm_rc φ d n (fun i ↦ rexpCarrierHom e (a i)) hu hf_pos
    (hdiff_f u hu_df)
  have hW_inf : isInfinitesimal (u * derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u /
      evalTot ψW (fun i ↦ rexpCarrierHom e (a i)) u) := by
    rw [hW_deriv.2]
    have hdq : (d : ℝ) * (q : ℝ) = (n : ℝ) := by
      have h : (d : ℚ) * q = (n : ℚ) := by
        dsimp only [d, n]; rw [mul_comm]; exact Rat.mul_den_eq_num q
      exact_mod_cast h
    have hrew : rexpRealHom K (d : ℝ) *
        (u * derivTot φ (fun i ↦ rexpCarrierHom e (a i)) u /
          evalTot φ (fun i ↦ rexpCarrierHom e (a i)) u) - rexpRealHom K (n : ℝ) =
        rexpRealHom K (d : ℝ) *
          ((u * derivTot φ (fun i ↦ rexpCarrierHom e (a i)) u /
            evalTot φ (fun i ↦ rexpCarrierHom e (a i)) u) - rexpRealHom K (q : ℝ)) := by
      rw [mul_sub, ← map_mul, hdq]
    rw [hrew, hq]
    exact isInfinitesimal_mul_of_isFinite
      (isFinite_rexpRealHom (d : ℝ))
      (isInfinitesimal_sub_st hfin)
  obtain ⟨I_dW, hI_dW, hu_dW, hdiff_W⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiffAtForm ψW) (realize_isDiffAtForm_dense_real ψW) a hu_not
  rcases lt_trichotomy (derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u) 0 with
      hWp_neg | hWp_z | hWp_pos
  · obtain ⟨I_s, hI_s, hu_s, hneg_I⟩ :=
      exists_MOpenInterval_derivTot_neg e ψW a hu_not hWp_neg
    let I := I_dW ∩ I_s
    have hI : IsMOpenInterval e I := hI_dW.inter hI_s hu_dW hu_s
    obtain ⟨cLo, u₀, cHi, v₀, hI_par⟩ := hI.exists_openBound_params
    let ψ1 := negFuncForm ψW
    let ap : Fin (k + 4) → RexpCarrier M :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u₀) cHi) v₀
    have hinv := derivTot_invOnOpen_of_derivTot_pos ψ1 (fun i ↦ rexpCarrierHom e (a i))
      (cLo := rexpCarrierHom e cLo) (u := rexpCarrierHom e u₀)
      (cHi := rexpCarrierHom e cHi) (v := rexpCarrierHom e v₀) (x := u)
      ((hI_par u).mp ⟨hu_dW, hu_s⟩)
      (fun s hs ↦ (derivTot_negFuncForm_rc ψW _ (hdiff_W s ((hI_par s).mpr hs).1)).1)
      (fun s hs ↦ by
        rw [(derivTot_negFuncForm_rc ψW _ (hdiff_W s ((hI_par s).mpr hs).1)).2]
        exact neg_pos.mpr (hneg_I s ((hI_par s).mpr hs).2))
    let ψ2 := invOnOpenForm ψ1
    let ψ3 := shiftScaleForm ψ2
    let ap3 : Fin (k + 6) → RexpCarrier M := Fin.snoc (Fin.snoc ap 0) (-1)
    let v := evalTot ψW (fun i ↦ rexpCarrierHom e (a i)) u
    have hapK := snoc4_map (rexpCarrierHom e) a cLo u₀ cHi v₀
    have hap3K := snoc2_map (rexpCarrierHom e) ap 0 (-1)
    rw [map_zero, map_neg, map_one] at hap3K
    have harg : (0 : RexpCarrier K) + (-1) * v =
        evalTot ψ1 (fun i ↦ rexpCarrierHom e (a i)) u := by
      rw [evalTot_negFuncForm_rc]; ring
    have hψ3_v : evalTot ψ3 (fun i ↦ rexpCarrierHom e (ap3 i)) v = u := by
      rw [hap3K, evalTot_shiftScaleForm_rc, hapK, harg]; exact hinv.1
    have hψ3_d : derivTot ψ3 (fun i ↦ rexpCarrierHom e (ap3 i)) v =
        (derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u)⁻¹ := by
      rw [hap3K]
      have hsc := derivTot_shiftScaleForm_rc ψ2 (fun i ↦ rexpCarrierHom e (ap i)) 0 (-1)
        (x := v) (by rw [harg, hapK]; exact hinv.2.1)
      rw [hsc.2, harg, hapK, hinv.2.2, (derivTot_negFuncForm_rc ψW _ (hdiff_W u hu_dW)).2]
      field_simp [hWp_neg.ne]
    have hfin_inv := isFinite_logDeriv_of_not_mem_valMap_range e ψ3 ap3 hW_pos hW_not
      (hψ3_v.symm ▸ hu)
    rw [hψ3_v, hψ3_d] at hfin_inv
    have hne_L : u * derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u / v ≠ 0 :=
      div_ne_zero (mul_ne_zero hu.ne' hWp_neg.ne) hW_pos.ne'
    have hinv_eq : v * (derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u)⁻¹ / u =
        (u * derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u / v)⁻¹ := by
      field_simp [hu.ne', hW_pos.ne', hWp_neg.ne]
    rw [hinv_eq] at hfin_inv
    exact ((isFinite_inv_iff hne_L).mp hfin_inv) hW_inf
  · obtain ⟨I_z, hI_z, hu_z, hzero_I⟩ :=
      exists_MOpenInterval_derivTot_zero e ψW a hu_not hWp_z
    let I := I_dW ∩ I_z
    have hI : IsMOpenInterval e I := hI_dW.inter hI_z hu_dW hu_z
    obtain ⟨m, hmI⟩ := hI.exists_mem_range
    have heq := evalTot_eq_const_on_I hI ψW
      (fun i ↦ rexpCarrierHom e (a i)) ⟨hu_dW, hu_z⟩ hmI
      (fun s hs ↦ hdiff_W s hs.1) (fun s hs ↦ hzero_I s hs.2)
    rw [evalTot_comm_hom e ψW a m] at heq
    exact hW_not ⟨valAbs (evalTot ψW a m), by rw [valMap_valAbs, ← heq]⟩
  · obtain ⟨I_s, hI_s, hu_s, hpos_I⟩ :=
      exists_MOpenInterval_derivTot_pos e ψW a hu_not hWp_pos
    let I := I_dW ∩ I_s
    have hI : IsMOpenInterval e I := hI_dW.inter hI_s hu_dW hu_s
    obtain ⟨cLo, u₀, cHi, v₀, hI_par⟩ := hI.exists_openBound_params
    let ap : Fin (k + 4) → RexpCarrier M :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a cLo) u₀) cHi) v₀
    have hinv := derivTot_invOnOpen_of_derivTot_pos ψW (fun i ↦ rexpCarrierHom e (a i))
      (cLo := rexpCarrierHom e cLo) (u := rexpCarrierHom e u₀)
      (cHi := rexpCarrierHom e cHi) (v := rexpCarrierHom e v₀) (x := u)
      ((hI_par u).mp ⟨hu_dW, hu_s⟩)
      (fun s hs ↦ hdiff_W s ((hI_par s).mpr hs).1)
      (fun s hs ↦ hpos_I s ((hI_par s).mpr hs).2)
    have hapK := snoc4_map (rexpCarrierHom e) a cLo u₀ cHi v₀
    let v := evalTot ψW (fun i ↦ rexpCarrierHom e (a i)) u
    have hfin_inv := isFinite_logDeriv_of_not_mem_valMap_range e (invOnOpenForm ψW) ap
      hW_pos hW_not (by rw [hapK, hinv.1]; exact hu)
    rw [hapK, hinv.1, hinv.2.2] at hfin_inv
    have hne_L : u * derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u / v ≠ 0 :=
      div_ne_zero (mul_ne_zero hu.ne' hWp_pos.ne') hW_pos.ne'
    have hinv_eq : v * (derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u)⁻¹ / u =
        (u * derivTot ψW (fun i ↦ rexpCarrierHom e (a i)) u / v)⁻¹ := by
      field_simp [hu.ne', hW_pos.ne', hWp_pos.ne']
    rw [hinv_eq] at hfin_inv
    exact ((isFinite_inv_iff hne_L).mp hfin_inv) hW_inf

/-- **Valuation Property along a New Value**: if `u > 0` in `RexpCarrier K` has
`valAbs u ∉ (valMap e).range` and `evalTot ψ (e ∘ a) u ≠ 0`, then there exists `q : ℚ`
such that
`valAbs (evalTot ψ (e ∘ a) u) - q • valAbs u ∈ (valMap e).range`. -/
public theorem valuation_property_of_not_mem_valMap_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (a : Fin k → RexpCarrier M) {u : RexpCarrier K} (hu : 0 < u)
    (hval : valAbs u ∉ (valMap e).range)
    (hf_ne : evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u ≠ 0) :
    ∃ q : ℚ, valAbs (evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) u) -
      q • valAbs u ∈ (valMap e).range := by
  rcases lt_or_gt_of_ne hf_ne with hneg | hpos
  · obtain ⟨q, _, hq⟩ :=
      valuation_property_pos_of_not_mem_valMap_range e (negFuncForm ψ) a hu hval
      (by rw [evalTot_negFuncForm_rc]; exact neg_pos.mpr hneg)
    rw [evalTot_negFuncForm_rc, valAbs_neg] at hq
    exact ⟨q, hq⟩
  · obtain ⟨q, _, hq⟩ := valuation_property_pos_of_not_mem_valMap_range e ψ a hu hval hpos
    exact ⟨q, hq⟩


/-- **No Logarithmic-Derivative Unit**: for `v > 0` with `valAbs v ∉ (valMap e).range` and
`g'(v) > 0`, it is impossible that `valAbs (v * g'(v)) ∈ (valMap e).range` (since otherwise the
real window transfer produces a `ℝ_rexp`-definable function pinched by `log R`, contradicting
polynomially bounded o-minimality). -/
public theorem no_log_deriv_unit_of_not_mem_valMap_range {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {k : ℕ}
    (ψg : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
    (ap : Fin k → RexpCarrier M) {v : RexpCarrier K}
    (hv_pos : 0 < v) (hv_not : valAbs v ∉ (valMap e).range)
    (hdiff_v : (isDiffAtForm ψg).Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (ap i)) v))
    (hgpv_pos : 0 < derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v)
    (hvg_mem : valAbs (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) ∈
      (valMap e).range) : False := by
  obtain ⟨γM, hγM⟩ := hvg_mem
  obtain ⟨⟨cM, hcM_pos⟩, hγM_rep⟩ := Quotient.exists_rep γM
  have hcM_val : valAbs (rexpCarrierHom e cM) =
      valAbs (v * derivTot ψg (fun i ↦ rexpCarrierHom e (ap i)) v) := by
    rw [← valMap_valAbs, valAbs_of_pos hcM_pos]
    change valMap e (Quotient.mk (valSetoid M) ⟨cM, hcM_pos⟩) = _
    rw [hγM_rep, hγM]
  let ψ1 := scaleFuncForm ψg
  let ap1 : Fin (k + 1) → RexpCarrier M := Fin.snoc ap cM⁻¹
  have hap1K := snoc1_map (rexpCarrierHom e) ap cM⁻¹
  have hsc_v := derivTot_scaleFuncForm_rc ψg (fun i ↦ rexpCarrierHom e (ap i))
    (rexpCarrierHom e cM⁻¹) hdiff_v
  have hcM_posK : (0 : RexpCarrier K) < rexpCarrierHom e cM := by
    simpa only [map_zero] using rexpCarrierHom_strictMono e hcM_pos
  have hcMinv_posK : (0 : RexpCarrier K) < rexpCarrierHom e cM⁻¹ := by
    rw [map_inv₀]; exact inv_pos.mpr hcM_posK
  have hunit_pos : 0 < v * derivTot ψ1 (fun i ↦ rexpCarrierHom e (ap1 i)) v := by
    rw [hap1K, hsc_v.2]
    exact mul_pos hv_pos (mul_pos hcMinv_posK hgpv_pos)
  have hunit_val : valAbs (v * derivTot ψ1 (fun i ↦ rexpCarrierHom e (ap1 i)) v) = 0 := by
    rw [hap1K, hsc_v.2, ← mul_assoc, mul_comm v, mul_assoc,
      valAbs_mul hcMinv_posK.ne' (mul_pos hv_pos hgpv_pos).ne', map_inv₀,
      valAbs_inv hcM_posK.ne', hcM_val, neg_add_cancel]
  have hunit : isArchUnit (v * derivTot ψ1 (fun i ↦ rexpCarrierHom e (ap1 i)) v) :=
    (valAbs_eq_zero_iff hunit_pos.ne').mp hunit_val
  let r₀ : ℝ := st (v * derivTot ψ1 (fun i ↦ rexpCarrierHom e (ap1 i)) v)
  have hr₀_pos : 0 < r₀ := st_pos_of_isArchUnit_pos hunit_pos hunit
  have hinf := isInfinitesimal_sub_st hunit.1
  have hlt_half := (isInfinitesimal_iff_forall_pos_real.mp hinf) (r₀ / 2) (half_pos hr₀_pos)
  rw [abs_lt] at hlt_half
  have hloK : rexpRealHom K (r₀ / 2) <
      v * derivTot ψ1 (fun i ↦ rexpCarrierHom e (ap1 i)) v := by
    have h1 := hlt_half.1
    have h2 : rexpRealHom K r₀ - rexpRealHom K (r₀ / 2) = rexpRealHom K (r₀ / 2) := by
      rw [← map_sub]; congr 1; ring
    linarith
  have hhiK : v * derivTot ψ1 (fun i ↦ rexpCarrierHom e (ap1 i)) v <
      rexpRealHom K (2 * r₀) := by
    have h1 := hlt_half.2
    have h2 : rexpRealHom K r₀ + rexpRealHom K (r₀ / 2) < rexpRealHom K (2 * r₀) := by
      rw [← map_add]; exact rexpRealHom_strictMono K (by linarith)
    linarith
  let va {n : ℕ} (i : Fin (k + 1)) : Lr.Term (Fin (1 + ((k + 1) + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 i.castSucc))
  let vs {n : ℕ} : Lr.Term (Fin (1 + ((k + 1) + 1)) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd 1 (Fin.last (k + 1))))
  let vd : Lr.Term (Fin (1 + ((k + 1) + 1)) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let clo : Lr.Term (Fin (1 + ((k + 1) + 1)) ⊕ Fin 1) := reConstTerm rexpFunctionFamily (r₀ / 2)
  let chi : Lr.Term (Fin (1 + ((k + 1) + 1)) ⊕ Fin 1) := reConstTerm rexpFunctionFamily (2 * r₀)
  let body : Lr.Formula (Fin (1 + ((k + 1) + 1))) :=
    substLastFormula (isDiffAtForm ψ1) va vs ⊓
    (substLast2Formula (totGraphForm (hasDerivAtForm ψ1)) va vs vd ⊓
      reLtForm rexpFunctionFamily clo (reMulTerm rexpFunctionFamily vs vd) ⊓
      reLtForm rexpFunctionFamily (reMulTerm rexpFunctionFamily vs vd) chi).ex
  have hbody_K : ∀ R : ℝ, 4 < R →
      body.Realize (Fin.append ![rexpRealHom K R]
        (Fin.snoc (fun i ↦ rexpCarrierHom e (ap1 i)) v)) := fun R _ ↦ by
    rw [Formula.Realize]
    simp only [body, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      realize_substLastFormula, realize_substLast2Formula, realize_reLtForm,
      realize_reConstTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      rc_funMap_const, rc_funMap_mul, rc_relMap_le, not_le,
      Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
      va, vs, vd, clo, chi, snoc1_0, ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun]
    exact ⟨by rw [hap1K]; exact hsc_v.1, derivTot ψ1 _ v, ⟨rfl, hloK⟩, hhiK⟩
  have hex_R := exists_real_window_of_rc_point e body ap1 hv_pos hv_not hbody_K
  obtain ⟨L, hL_def, hL_spec⟩ := exists_eventuallyDefinable_evalPair ψ1 (windowForallForm body)
    none hex_R fun _ _ _ _ _ ↦ ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  have hunpack : ∀ R : ℝ, ∀ (a' : Fin (k + 1) → ℝ) (v' : ℝ),
      (windowForallForm body).Realize (Fin.append ![R] (Fin.snoc a' v')) →
      0 < v' ∧
        (∀ s ∈ Set.Ioo v' (R * v'), DifferentiableAt ℝ (evalTot ψ1 a') s) ∧
        (∀ s ∈ Set.Ioo v' (R * v'), r₀ / 2 ≤ s * deriv (evalTot ψ1 a') s) ∧
        (∀ s ∈ Set.Ioo v' (R * v'), s * deriv (evalTot ψ1 a') s ≤ 2 * r₀) := by
    intro R a' v' hwin
    rw [realize_windowForallForm_real] at hwin
    have hpt : ∀ s ∈ Set.Ioo v' (R * v'),
        DifferentiableAt ℝ (evalTot ψ1 a') s ∧
        r₀ / 2 < s * deriv (evalTot ψ1 a') s ∧
        s * deriv (evalTot ψ1 a') s < 2 * r₀ := fun s hs ↦ by
      have h := hwin.2 s hs
      rw [Formula.Realize] at h
      simp only [body, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
        realize_substLastFormula, realize_substLast2Formula, realize_reLtForm,
        realize_reConstTerm, realize_reMulTerm, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        real_funMap_const, real_funMap_mul, real_relMap_le, not_le,
        Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc,
        va, vs, vd, clo, chi, snoc1_0, realize_isDiffAtForm_real,
        ← evalTot_eq_iff, evalTot_hasDerivAtForm_fun] at h
      obtain ⟨hd, _, ⟨rfl, h1⟩, h2⟩ := h
      rw [derivTot_eq_deriv_real ψ1 a' hd] at h1 h2
      exact ⟨hd, h1, h2⟩
    exact ⟨hwin.1, fun s hs ↦ (hpt s hs).1, fun s hs ↦ (hpt s hs).2.1.le,
      fun s hs ↦ (hpt s hs).2.2.le⟩
  refine not_eventuallyDefinable_of_log_pinch hr₀_pos hL_def (fun R hR ↦ ?_) (fun R hR ↦ ?_)
  · obtain ⟨a', v', hwin, hLR⟩ := hL_spec R hR
    obtain ⟨hv', hd', hlo', _⟩ := hunpack R a' v' hwin
    rw [hLR]; exact real_diff_ge_of_mul_deriv_ge hv' hR hd' hlo'
  · obtain ⟨a', v', hwin, hLR⟩ := hL_spec R hR
    obtain ⟨hv', hd', _, hhi'⟩ := hunpack R a' v' hwin
    rw [hLR]; exact real_diff_le_of_mul_deriv_le hv' hR hd' hhi'

end Real
