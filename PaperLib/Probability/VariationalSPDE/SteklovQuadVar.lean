module

public import PaperLib.Probability.VariationalSPDE.SteklovMoments

/-!
# Steklov Quadratic-Variation Convergence in `L¹`

This module proves `L¹(P)` convergence of the Steklov quadratic-variation averages
`h_n⁻¹ ∫_0^{t - h_n} ‖I(r + h_n) - I(r)‖² dr → ∫_0^t ‖Φ_s‖_{HS}² ds` for every cylindrical
Hilbert–Schmidt Wiener integral `I` of `Φ` on `[0, T]`:

* `ProbabilityTheory.tendsto_steklov_norm_sq_wiener_L1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

section SteklovWienerQuadVar

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
  {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

/-- `L¹(P)` Steklov quadratic-variation convergence for a single bounded elementary step integrand
`(n, F, τ, Ψ)`. -/
private lemma tendsto_steklov_norm_sq_elem_L1
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)} {C : ℝ}
    (hτ0 : τ 0 = 0) (hτ : MonotoneOn τ (Set.Iic n))
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨbd : ∀ i < n, ∀ k ∈ F, ∀ ω, ‖Ψ i ω (e k)‖ ≤ C) (hC : 0 ≤ C)
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P)
    {t : ℝ≥0} (htT : t ≤ T)
    {h : ℕ → ℝ} (hh_pos : ∀ m, 0 < h m) (hh_lt : ∀ m, h m < (t : ℝ))
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    let S (s : ℝ) (ω : Ω) : U →L[ℝ] H := hsStepApprox e F τ Ψ n s ω
    let E (u : ℝ≥0) (ω : Ω) : H :=
      cylindricalElemIntegral e β (fun i ↦ min (τ i) u) Ψ F n ω
    Tendsto (fun m ↦ ∫ ω,
        |(h m)⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h m),
            ‖E (r + h m).toNNReal ω - E r.toNNReal ω‖ ^ 2) -
          ∫ s in Set.Icc (0 : ℝ) t, (S s ω).hilbertSchmidtNorm ^ 2| ∂P)
      atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro S E
  have hE := isCylindricalHSWienerIntegral_cylindricalElemIntegral hβ e T hτ hΨm hΨ₂
  let a (i : ℕ) : ℝ≥0 := min (τ i) t
  have ha0 : a 0 = 0 := by simp [a, hτ0]
  have ha_mono : MonotoneOn a (Set.Iic n) := fun i hi j hj hij ↦
    min_le_min_right t (hτ hi hj hij)
  have hS_hs_bd (s : ℝ) (ω : Ω) : (S s ω).hilbertSchmidtNorm ^ 2 ≤ (F.card : ℝ) * C ^ 2 := by
    by_cases hmem : ∃ i ∈ Finset.range n, s ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
    · obtain ⟨i₀, hi₀, hsi₀⟩ := hmem
      have hi₀' := Finset.mem_range.mp hi₀
      have hdisj : ∀ j ∈ Finset.range n, j ≠ i₀ → s ∉ Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ) := by
        intro j hj hji hsj
        have hj' := Finset.mem_range.mp hj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hle : τ (j + 1) ≤ τ i₀ :=
            hτ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hj')) (Set.mem_Iic.mpr hi₀'.le)
              (Nat.succ_le_of_lt hlt)
          exact hsi₀.1.not_ge (hsj.2.trans (NNReal.coe_le_coe.mpr hle))
        · have hle : τ (i₀ + 1) ≤ τ j :=
            hτ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi₀')) (Set.mem_Iic.mpr hj'.le)
              (Nat.succ_le_of_lt hgt)
          exact hsj.1.not_ge (hsi₀.2.trans (NNReal.coe_le_coe.mpr hle))
      have hSeq : S s ω = ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i₀ ω (e k)) := by
        dsimp only [S]
        rw [hsStepApprox_def, Finset.sum_eq_single i₀
          (fun j hj hji ↦ Set.indicator_of_notMem (hdisj j hj hji) _)
          (fun h ↦ absurd hi₀ h), Set.indicator_of_mem hsi₀]
      rw [hSeq]
      have hhs_eq : (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i₀ ω (e k))).hilbertSchmidtNorm ^ 2 =
          ∑ k ∈ F, ‖Ψ i₀ ω (e k)‖ ^ 2 := by
        have hhs : (S s ω).IsHilbertSchmidt := isHilbertSchmidt_hsStepApprox e F τ Ψ n s ω
        rw [hSeq] at hhs
        rw [← hhs.tsum_norm_sq_apply e]
        have hTe (j : κ) :
            (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ i₀ ω (e k))) (e j) =
              if j ∈ F then Ψ i₀ ω (e j) else 0 := by
          simp only [FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          have horth (k : κ) : ⟪e k, e j⟫_ℝ = if k = j then 1 else 0 :=
            orthonormal_iff_ite.mp e.orthonormal k j
          simp_rw [horth]
          by_cases hj : j ∈ F
          · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun h ↦ absurd hj h)]
            simp [hj]
          · rw [Finset.sum_eq_zero fun k hk ↦ by
              simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]]
            simp [hj]
        rw [tsum_eq_sum (s := F) fun j hj ↦ by simp [hTe j, hj]]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hTe j, hj]
      rw [hhs_eq]
      calc ∑ k ∈ F, ‖Ψ i₀ ω (e k)‖ ^ 2
          ≤ ∑ _k ∈ F, C ^ 2 := Finset.sum_le_sum fun k hk ↦
            pow_le_pow_left₀ (norm_nonneg _) (hΨbd i₀ hi₀' k hk ω) 2
        _ = (F.card : ℝ) * C ^ 2 := by simp
    · push Not at hmem
      have hS0 : S s ω = 0 := by
        dsimp only [S]; rw [hsStepApprox_def]
        exact Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hmem i hi) _
      rw [hS0, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
      positivity
  have hstep_bound (m : ℕ) :
      ∫ ω, |(h m)⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h m),
            ‖E (r + h m).toNNReal ω - E r.toNNReal ω‖ ^ 2) -
          ∫ s in Set.Icc (0 : ℝ) t, (S s ω).hilbertSchmidtNorm ^ 2| ∂P ≤
        (n : ℝ) * ((F.card : ℝ) ^ 2 * C ^ 2 *
            Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * h m * (t : ℝ)) +
          3 * h m * (F.card : ℝ) * C ^ 2) := by
    set hh := h m
    have hh0 : 0 < hh := hh_pos m
    have hht : hh < (t : ℝ) := hh_lt m
    let c (i : ℕ) : ℝ := min (a i : ℝ) ((t : ℝ) - hh)
    let d (i : ℕ) : ℝ := max (c i) (c (i + 1) - hh)
    have hc0 : c 0 = 0 := by
      simp only [c, ha0, NNReal.coe_zero]; exact min_eq_left (sub_nonneg.mpr hht.le)
    have hc_mono : MonotoneOn c (Set.Iic n) := fun i hi j hj hij ↦
      min_le_min_right _ (NNReal.coe_le_coe.mpr (ha_mono hi hj hij))
    have hc_nn (i : ℕ) (hi : i ≤ n) : 0 ≤ c i :=
      hc0 ▸ hc_mono (Set.mem_Iic.mpr (Nat.zero_le n)) (Set.mem_Iic.mpr hi) (Nat.zero_le i)
    have hc_le_th (i : ℕ) : c i ≤ (t : ℝ) - hh := min_le_right _ _
    have hd_ge (i : ℕ) : c i ≤ d i := le_max_left _ _
    have hd_le (i : ℕ) (hi : i < n) : d i ≤ c (i + 1) := by
      refine max_le (hc_mono (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi))
        (Nat.le_succ i)) (by linarith)
    let fE (r : ℝ) (ω : Ω) : ℝ := ‖E (r + hh).toNNReal ω - E r.toNNReal ω‖ ^ 2
    have hfE_cont (ω : Ω) : Continuous (fun r : ℝ ↦ fE r ω) := by
      have hEc : Continuous (fun u : ℝ≥0 ↦ E u ω) := by
        refine continuous_finsetSum (Finset.range n) fun i _ ↦
          continuous_finsetSum F fun k _ ↦ ?_
        exact (((hβ.continuous_path k ω).comp (continuous_const.min continuous_id)).sub
          ((hβ.continuous_path k ω).comp (continuous_const.min continuous_id))).smul
            continuous_const
      exact ((continuous_pow 2).comp continuous_norm).comp
        ((hEc.comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).sub
          (hEc.comp continuous_real_toNNReal))
    have hsplit_all (ω : Ω) :
        ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - hh), fE r ω =
          ∑ i ∈ Finset.range n,
            ((∫ r in Set.Icc (c i) (d i), fE r ω) +
              (∫ r in Set.Icc (d i) (c (i + 1)), fE r ω)) := by
      have hint_iv (x y : ℝ) : IntervalIntegrable (fun r ↦ fE r ω) volume x y :=
        (hfE_cont ω).intervalIntegrable x y
      have htel : ∫ r in (0 : ℝ)..(c n), fE r ω =
          ∑ i ∈ Finset.range n, ∫ r in (c i)..(c (i + 1)), fE r ω := by
        rw [← hc0]
        exact (intervalIntegral.sum_integral_adjacent_intervals
          (fun i _ ↦ hint_iv (c i) (c (i + 1)))).symm
      have htail : ∫ r in (c n)..((t : ℝ) - hh), fE r ω = 0 := by
        rw [intervalIntegral.integral_of_le (hc_le_th n)]
        by_cases hcn : c n < (t : ℝ) - hh
        · have han_lt : (a n : ℝ) < (t : ℝ) - hh := by
            have : c n = (a n : ℝ) := min_eq_left (by
              by_contra hge; push Not at hge
              dsimp only [c] at hcn
              rw [min_eq_right hge.le] at hcn; exact lt_irrefl _ hcn)
            rwa [← this]
          have hτn_eq : a n = τ n := min_eq_left (by
            have hlt : (a n : ℝ) < (t : ℝ) := by linarith
            have : a n < t := NNReal.coe_lt_coe.mp hlt
            by_contra hge; push Not at hge
            rw [show a n = t from min_eq_right hge.le] at this
            exact lt_irrefl _ this)
          refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
          have hcn_eq : c n = (τ n : ℝ) := by
            rw [← hτn_eq]; exact min_eq_left han_lt.le
          have hr_ge : τ n ≤ r.toNNReal := by
            refine NNReal.coe_le_coe.mp ?_
            rw [Real.coe_toNNReal r (by linarith [hc_nn n le_rfl, hr.1]), ← hcn_eq]
            exact hr.1.le
          have hrh_ge : τ n ≤ (r + hh).toNNReal :=
            hr_ge.trans (Real.toNNReal_le_toNNReal (by linarith))
          have heq : E (r + hh).toNNReal ω = E r.toNNReal ω := by
            simp only [E, cylindricalElemIntegral_apply]
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hi' := Finset.mem_range.mp hi
            have h1 : τ i ≤ τ n := hτ (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr le_rfl) hi'.le
            have h2 : τ (i + 1) ≤ τ n :=
              hτ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Set.mem_Iic.mpr le_rfl)
                (Nat.succ_le_of_lt hi')
            rw [min_eq_left (h1.trans hrh_ge), min_eq_left (h2.trans hrh_ge),
              min_eq_left (h1.trans hr_ge), min_eq_left (h2.trans hr_ge)]
          simp [fE, heq]
        · have heq : c n = (t : ℝ) - hh := le_antisymm (hc_le_th n) (le_of_not_gt hcn)
          rw [heq, Set.Ioc_self, setIntegral_empty]
      have hfull := intervalIntegral.integral_add_adjacent_intervals
        (hint_iv 0 (c n)) (hint_iv (c n) ((t : ℝ) - hh))
      rw [htail, add_zero, htel,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hht.le),
        ← integral_Icc_eq_integral_Ioc] at hfull
      rw [← hfull]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_iv (c i) (d i)) (hint_iv (d i) (c (i + 1))),
        intervalIntegral.integral_of_le (hd_ge i),
        intervalIntegral.integral_of_le (hd_le i hi'),
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    let Δ (j : κ) (r : ℝ) (ω : Ω) : ℝ := β j (r + hh).toNNReal ω - β j r.toNNReal ω
    let c_kl (k l : κ) : ℝ := if k = l then hh else 0
    let F_int (i : ℕ) (ω : Ω) : ℝ :=
      ∑ k ∈ F, ∑ l ∈ F, C ^ 2 *
        |hh⁻¹ * ∫ r in Set.Icc (c i) (c (i + 1) - hh), (Δ k r ω * Δ l r ω - c_kl k l)|
    let G_cor (i : ℕ) (ω : Ω) : ℝ := hh⁻¹ * ∫ r in Set.Icc (d i) (c (i + 1)), fE r ω
    have hpt_bound (ω : Ω) :
        |hh⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - hh), fE r ω) -
            ∫ s in Set.Icc (0 : ℝ) t, (S s ω).hilbertSchmidtNorm ^ 2| ≤
          ∑ i ∈ Finset.range n,
            (F_int i ω + 2 * hh * (F.card : ℝ) * C ^ 2 + G_cor i ω) := by
      rw [hsplit_all ω, Finset.mul_sum,
        integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ Ψ t ω, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi' := Finset.mem_range.mp hi
      have hlen_diff : 0 ≤ ((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i) ∧
          ((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i) ≤ 2 * hh := by
        have hstep_a : (a i : ℝ) ≤ (a (i + 1) : ℝ) :=
          NNReal.coe_le_coe.mpr (ha_mono hi'.le (Nat.succ_le_of_lt hi') (Nat.le_succ i))
        have hci_le : c i ≤ (a i : ℝ) := min_le_left _ _
        have hci1_le : c (i + 1) ≤ (a (i + 1) : ℝ) := min_le_left _ _
        have hci_ge : (a i : ℝ) - hh ≤ c i := by
          dsimp only [c]; refine le_min (by linarith) ?_
          linarith [NNReal.coe_le_coe.mpr (min_le_right (τ i) t)]
        have hci1_ge : (a (i + 1) : ℝ) - hh ≤ c (i + 1) := by
          dsimp only [c]; refine le_min (by linarith) ?_
          linarith [NNReal.coe_le_coe.mpr (min_le_right (τ (i + 1)) t)]
        have hci_diff : c (i + 1) - c i ≤ (a (i + 1) : ℝ) - (a i : ℝ) := by
          dsimp only [c]
          rcases le_total (a i : ℝ) ((t : ℝ) - hh) with h1 | h1
          · rw [min_eq_left h1]; linarith [min_le_left (a (i + 1) : ℝ) ((t : ℝ) - hh)]
          · rw [min_eq_right h1, min_eq_right (h1.trans hstep_a)]; linarith
        refine ⟨by linarith [hd_le i hi'], by linarith [le_max_right (c i) (c (i + 1) - hh)]⟩
      have hsum_norm_le : ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 ≤ (F.card : ℝ) * C ^ 2 := by
        calc ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2
            ≤ ∑ _k ∈ F, C ^ 2 := Finset.sum_le_sum fun k hk ↦
              pow_le_pow_left₀ (norm_nonneg _) (hΨbd i hi' k hk ω) 2
          _ = (F.card : ℝ) * C ^ 2 := by simp
      have hG_nn : 0 ≤ G_cor i ω :=
        mul_nonneg (inv_nonneg.mpr hh0.le)
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      have hint_fluct :
          |hh⁻¹ * (∫ r in Set.Icc (c i) (d i), fE r ω) -
              (d i - c i) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2| ≤ F_int i ω := by
        by_cases hlt : c i < d i
        · have hd_eq : d i = c (i + 1) - hh := by
            rcases max_choice (c i) (c (i + 1) - hh) with h | h
            · linarith
            · exact h
          have hci_lt_th : c i < (t : ℝ) - hh := by
            calc c i < d i := hlt
              _ = c (i + 1) - hh := hd_eq
              _ ≤ (t : ℝ) - hh - hh := by linarith [hc_le_th (i + 1)]
              _ < (t : ℝ) - hh := by linarith
          have hci_eq_ai : c i = (a i : ℝ) := by
            dsimp only [c]
            by_contra hne
            have : (t : ℝ) - hh ≤ (a i : ℝ) := by
              by_contra h2; push Not at h2; exact hne (min_eq_left h2.le)
            dsimp only [c] at hci_lt_th
            rw [min_eq_right this] at hci_lt_th; exact lt_irrefl _ hci_lt_th
          have hτi_eq : τ i = a i := by
            have hai_lt : (a i : ℝ) < (t : ℝ) := by linarith
            have hai_lt' : a i < t := NNReal.coe_lt_coe.mp hai_lt
            by_contra hne
            have : t ≤ τ i := by
              by_contra h2; push Not at h2; exact hne (min_eq_left h2.le).symm
            rw [show a i = t from min_eq_right this] at hai_lt'
            exact lt_irrefl _ hai_lt'
          have hfE_expand (r : ℝ) (hr : r ∈ Set.Icc (c i) (d i)) :
              fE r ω = ∑ k ∈ F, ∑ l ∈ F,
                (Δ k r ω * Δ l r ω) * ⟪Ψ i ω (e k), Ψ i ω (e l)⟫_ℝ := by
            have hr0 : 0 ≤ r := (hc_nn i hi'.le).trans hr.1
            have h1 : τ i ≤ r.toNNReal := by
              rw [hτi_eq, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr0, ← hci_eq_ai]
              exact hr.1
            have h2 : r.toNNReal ≤ (r + hh).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
            have h3 : (r + hh).toNNReal ≤ τ (i + 1) := by
              refine Real.toNNReal_le_iff_le_coe.mpr ?_
              have : r + hh ≤ c (i + 1) := by linarith [hr.2, hd_eq]
              exact this.trans ((min_le_left _ _).trans (NNReal.coe_le_coe.mpr (min_le_left _ _)))
            dsimp only [fE]
            rw [cylindricalElemIntegral_sub_on_cell hτ hi' h1 h2 h3 ω,
              ← real_inner_self_eq_norm_sq, sum_inner]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [real_inner_smul_left, real_inner_smul_right]; ring
          have hconst_term :
              (d i - c i) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 =
                ∑ k ∈ F, ∑ l ∈ F, ⟪Ψ i ω (e k), Ψ i ω (e l)⟫_ℝ *
                  (hh⁻¹ * ∫ _r in Set.Icc (c i) (d i), c_kl k l) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.sum_eq_single k]
            · simp only [c_kl, ↓reduceIte, setIntegral_const, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), smul_eq_mul,
                real_inner_self_eq_norm_sq]
              field_simp [hh0.ne']
            · intro l _ hlk; simp [c_kl, hlk.symm]
            · intro hnot; exact absurd hk hnot
          have hΔ_cont (j : κ) : Continuous (fun r : ℝ ↦ Δ j r ω) :=
            ((hβ.continuous_path j ω).comp
              (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).sub
              ((hβ.continuous_path j ω).comp continuous_real_toNNReal)
          have hint_Δ (k l : κ) :
              IntegrableOn (fun r ↦ Δ k r ω * Δ l r ω) (Set.Icc (c i) (d i)) :=
            ((hΔ_cont k).mul (hΔ_cont l)).continuousOn.integrableOn_Icc
          have hint_kl (k l : κ) :
              IntegrableOn (fun r ↦ (Δ k r ω * Δ l r ω) * ⟪Ψ i ω (e k), Ψ i ω (e l)⟫_ℝ)
                (Set.Icc (c i) (d i)) :=
            (((hΔ_cont k).mul (hΔ_cont l)).mul continuous_const).continuousOn.integrableOn_Icc
          have hIcc_eq : hh⁻¹ * ∫ r in Set.Icc (c i) (d i), fE r ω =
              ∑ k ∈ F, ∑ l ∈ F, ⟪Ψ i ω (e k), Ψ i ω (e l)⟫_ℝ *
                (hh⁻¹ * ∫ r in Set.Icc (c i) (d i), Δ k r ω * Δ l r ω) := by
            rw [setIntegral_congr_fun measurableSet_Icc hfE_expand,
              integral_finsetSum F fun k _ ↦ integrable_finsetSum F fun l _ ↦ hint_kl k l,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum F fun l _ ↦ hint_kl k l, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [integral_mul_const]; ring
          rw [hIcc_eq, hconst_term, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
          rw [← mul_sub, ← mul_sub, ← integral_sub (hint_Δ k l)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)),
            abs_mul, hd_eq]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact (abs_real_inner_le_norm _ _).trans
            (by nlinarith [hΨbd i hi' k hk ω, hΨbd i hi' l hl ω,
              norm_nonneg (Ψ i ω (e k)), norm_nonneg (Ψ i ω (e l))])
        · have hd_eq : d i = c i := le_antisymm (le_of_not_gt hlt) (hd_ge i)
          rw [hd_eq, integral_Icc_eq_integral_Ioc, Set.Ioc_self, setIntegral_empty, sub_self,
            mul_zero, zero_mul, sub_zero, abs_zero]
          exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
            mul_nonneg (sq_nonneg C) (abs_nonneg _)
      have ha_coe (j : ℕ) : (a j : ℝ) = min (τ j : ℝ) (t : ℝ) := NNReal.coe_min (τ j) t
      have hrew : hh⁻¹ * ((∫ r in Set.Icc (c i) (d i), fE r ω) +
            ∫ r in Set.Icc (d i) (c (i + 1)), fE r ω) -
            ((a (i + 1) : ℝ) - (a i : ℝ)) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 =
          (hh⁻¹ * (∫ r in Set.Icc (c i) (d i), fE r ω) -
            (d i - c i) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2) -
          (((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i)) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 +
          G_cor i ω := by dsimp only [G_cor]; ring
      rw [← ha_coe (i + 1), ← ha_coe i, hrew]
      have hterm2 : |(((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i)) *
            ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2| ≤ 2 * hh * (F.card : ℝ) * C ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hlen_diff.1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        calc (((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i)) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2
            ≤ (2 * hh) * ((F.card : ℝ) * C ^ 2) :=
              mul_le_mul hlen_diff.2 hsum_norm_le
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = 2 * hh * (F.card : ℝ) * C ^ 2 := by ring
      calc |(hh⁻¹ * (∫ r in Set.Icc (c i) (d i), fE r ω) -
              (d i - c i) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2) -
            (((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i)) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2 +
            G_cor i ω|
          ≤ |(hh⁻¹ * (∫ r in Set.Icc (c i) (d i), fE r ω) -
              (d i - c i) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2) -
            (((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i)) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2| +
            |G_cor i ω| := abs_add_le _ _
        _ ≤ |hh⁻¹ * (∫ r in Set.Icc (c i) (d i), fE r ω) -
              (d i - c i) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2| +
            |(((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i)) *
              ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2| + G_cor i ω := by
            rw [abs_of_nonneg hG_nn]; linarith [abs_sub
              (hh⁻¹ * (∫ r in Set.Icc (c i) (d i), fE r ω) -
                (d i - c i) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2)
              ((((a (i + 1) : ℝ) - (a i : ℝ)) - (d i - c i)) * ∑ k ∈ F, ‖Ψ i ω (e k)‖ ^ 2)]
        _ ≤ F_int i ω + 2 * hh * (F.card : ℝ) * C ^ 2 + G_cor i ω := by linarith
    have hF_int_int (i : ℕ) (hi : i < n) :
        Integrable (F_int i) P ∧
          ∫ ω, F_int i ω ∂P ≤ (F.card : ℝ) ^ 2 * C ^ 2 *
            Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * hh * (t : ℝ)) := by
      have hkl_int (k l : κ) :
          Integrable (fun ω ↦ |hh⁻¹ * ∫ r in Set.Icc (c i) (c (i + 1) - hh),
              (Δ k r ω * Δ l r ω - c_kl k l)|) P ∧
            ∫ ω, |hh⁻¹ * ∫ r in Set.Icc (c i) (c (i + 1) - hh),
              (Δ k r ω * Δ l r ω - c_kl k l)| ∂P ≤
              Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * hh * (t : ℝ)) := by
        have hstep_c : c i ≤ c (i + 1) :=
          hc_mono (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
        have hvar := integral_sq_steklov_brownian_prod_sub_le hβ k l (hc_nn i hi.le) hstep_c hh0
        have hsm_Z : AEStronglyMeasurable (fun ω ↦ hh⁻¹ * ∫ r in Set.Icc (c i) (c (i + 1) - hh),
            (Δ k r ω * Δ l r ω - c_kl k l)) P := by
          by_cases hlt : c (i + 1) - hh ≤ c i
          · have hzero : (fun ω ↦ hh⁻¹ * ∫ r in Set.Icc (c i) (c (i + 1) - hh),
                (Δ k r ω * Δ l r ω - c_kl k l)) = fun _ ↦ 0 := by
              ext ω
              rcases lt_or_eq_of_le hlt with h1 | h1
              · rw [Set.Icc_eq_empty (not_le.mpr h1), setIntegral_empty, mul_zero]
              · rw [h1, integral_Icc_eq_integral_Ioc, Set.Ioc_self, setIntegral_empty, mul_zero]
            rw [hzero]; exact aestronglyMeasurable_const
          · push Not at hlt
            have hshift (ω : Ω) : ∫ r in Set.Icc (c i) (c (i + 1) - hh),
                (Δ k r ω * Δ l r ω - c_kl k l) =
                ∫ u in Set.Icc (0 : ℝ) (c (i + 1) - hh - c i),
                  (Δ k (c i + u) ω * Δ l (c i + u) ω - c_kl k l) := by
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
              have hs := intervalIntegral.integral_comp_add_left
                (fun r ↦ Δ k r ω * Δ l r ω - c_kl k l) (c i) (a := 0) (b := c (i + 1) - hh - c i)
              rw [add_zero, show c i + (c (i + 1) - hh - c i) = c (i + 1) - hh by ring] at hs
              rw [← hs, intervalIntegral.integral_of_le (sub_nonneg.mpr hlt.le),
                ← integral_Icc_eq_integral_Ioc]
            simp_rw [hshift]
            refine AEStronglyMeasurable.const_mul ?_ hh⁻¹
            refine aestronglyMeasurable_setIntegral_Icc_of_continuousOn (sub_pos.mpr hlt)
              (fun u _ ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
            · have hΔm (j : κ) : StronglyMeasurable (fun ω ↦ Δ j (c i + u) ω) :=
                ((hβ.isCylindricalPreBrownian.stronglyAdapted j (c i + u + hh).toNNReal).mono
                  (ℱ.le _)).sub
                  ((hβ.isCylindricalPreBrownian.stronglyAdapted j (c i + u).toNNReal).mono (ℱ.le _))
              exact ((hΔm k).mul (hΔm l)).sub stronglyMeasurable_const
            · have hΔc (j : κ) : Continuous (fun u : ℝ ↦ Δ j (c i + u) ω) :=
                ((hβ.continuous_path j ω).comp
                  (continuous_real_toNNReal.comp
                    ((continuous_const.add continuous_id).add continuous_const))).sub
                  ((hβ.continuous_path j ω).comp
                    (continuous_real_toNNReal.comp (continuous_const.add continuous_id)))
              exact (((hΔc k).mul (hΔc l)).sub continuous_const).continuousOn
        refine ⟨((memLp_two_iff_integrable_sq hsm_Z).mpr hvar.1 |>.integrable one_le_two).abs,
          (integral_abs_le_sqrt_integral_sq hsm_Z hvar.1).trans ?_⟩
        refine Real.sqrt_le_sqrt (hvar.2.trans ?_)
        have hdiff_le_t : c (i + 1) - c i ≤ (t : ℝ) := by
          linarith [hc_le_th (i + 1), hc_nn i hi.le]
        have hM₄_nn : 0 ≤ gaussianFourthMoment := gaussianFourthMoment_nonneg
        exact mul_le_mul_of_nonneg_left hdiff_le_t (by positivity)
      refine ⟨integrable_finsetSum F fun k _ ↦ integrable_finsetSum F fun l _ ↦
          (hkl_int k l).1.const_mul (C ^ 2), ?_⟩
      rw [integral_finsetSum F fun k _ ↦ integrable_finsetSum F fun l _ ↦
        (hkl_int k l).1.const_mul (C ^ 2)]
      calc ∑ k ∈ F, ∫ ω, (∑ l ∈ F, C ^ 2 *
              |hh⁻¹ * ∫ r in Set.Icc (c i) (c (i + 1) - hh), (Δ k r ω * Δ l r ω - c_kl k l)|) ∂P
          = ∑ k ∈ F, ∑ l ∈ F, C ^ 2 * ∫ ω,
              |hh⁻¹ * ∫ r in Set.Icc (c i) (c (i + 1) - hh),
                (Δ k r ω * Δ l r ω - c_kl k l)| ∂P := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum F fun l _ ↦ (hkl_int k l).1.const_mul (C ^ 2)]
            exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
        _ ≤ ∑ _k ∈ F, ∑ _l ∈ F, C ^ 2 *
              Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * hh * (t : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_left (hkl_int k l).2 (sq_nonneg C)
        _ = (F.card : ℝ) ^ 2 * C ^ 2 *
              Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * hh * (t : ℝ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have hG_cor_int (i : ℕ) (hi : i < n) :
        Integrable (G_cor i) P ∧ ∫ ω, G_cor i ω ∂P ≤ hh * (F.card : ℝ) * C ^ 2 := by
      have hd_nn : 0 ≤ d i := (hc_nn i hi.le).trans (hd_ge i)
      have hbh : c (i + 1) + hh ≤ (T : ℝ) := by
        linarith [hc_le_th (i + 1), NNReal.coe_le_coe.mpr htT]
      have hfub := integral_setIntegral_norm_sq_wiener_sub_eq hβ hE hd_nn (hd_le i hi) hh0 hbh
      refine ⟨hfub.1.const_mul hh⁻¹, ?_⟩
      rw [integral_const_mul, hfub.2.1]
      have hS_i := (integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e (T := T) le_rfl
        hτ hΨm hΨ₂).1
      have hhs_prog := hs_norm_sq_isStronglyProgressiveOn e hE.isStronglyProgressiveOn
        (fun s hs ω ↦ hE.isHilbertSchmidt hs ω)
      have hinner_le (r : ℝ) (hr : r ∈ Set.Icc (d i) (c (i + 1))) :
          ∫ ω, (∫ s in Set.Icc r (r + hh),
              (hsStepApprox e F τ Ψ n (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2) ∂P ≤
            hh * ((F.card : ℝ) * C ^ 2) := by
        have hsub : Set.Icc r (r + hh) ⊆ Set.Icc (0 : ℝ) T :=
          Set.Icc_subset_Icc (hd_nn.trans hr.1) (by linarith [hr.2, hbh])
        have hpt (ω : Ω) : ∫ s in Set.Icc r (r + hh),
            (hsStepApprox e F τ Ψ n (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2 ≤
            hh * ((F.card : ℝ) * C ^ 2) := by
          have hint_s : IntegrableOn (fun s : ℝ ↦
              (hsStepApprox e F τ Ψ n (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2)
              (Set.Icc r (r + hh)) :=
            ((hS_i ω).mono_set hsub).congr_fun
              (fun s hs ↦ by simp only [Real.coe_toNNReal s (hsub hs).1]) measurableSet_Icc
          have hle := setIntegral_mono_on hint_s
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
            fun s _ ↦ hS_hs_bd _ ω
          simpa only [setIntegral_const, Measure.real_def, Real.volume_Icc, add_sub_cancel_left,
            ENNReal.toReal_ofReal hh0.le, smul_eq_mul] using hle
        have hint_ω : Integrable (fun ω ↦ ∫ s in Set.Icc r (r + hh),
            (hsStepApprox e F τ Ψ n (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2) P :=
          integrable_setIntegral_Icc_sub hsub hhs_prog (fun _ _ _ ↦ sq_nonneg _)
            hE.ae_integrableOn_hilbertSchmidtNorm_sq hE.integrable_integral_hilbertSchmidtNorm_sq
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_mono hint_ω (integrable_const _) hpt
      have houter_le : ∫ r in Set.Icc (d i) (c (i + 1)),
          ∫ ω, (∫ s in Set.Icc r (r + hh),
            (hsStepApprox e F τ Ψ n (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2) ∂P ≤
          (c (i + 1) - d i) * (hh * ((F.card : ℝ) * C ^ 2)) := by
        have hmono := setIntegral_mono_on hfub.2.2
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hinner_le
        simpa only [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hd_le i hi)), smul_eq_mul] using hmono
      have hlen_cor : c (i + 1) - d i ≤ hh := by
        linarith [le_max_right (c i) (c (i + 1) - hh)]
      calc hh⁻¹ * ∫ r in Set.Icc (d i) (c (i + 1)), ∫ ω, (∫ s in Set.Icc r (r + hh),
              (hsStepApprox e F τ Ψ n (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2) ∂P
          ≤ hh⁻¹ * ((c (i + 1) - d i) * (hh * ((F.card : ℝ) * C ^ 2))) :=
            mul_le_mul_of_nonneg_left houter_le (inv_nonneg.mpr hh0.le)
        _ = (c (i + 1) - d i) * ((F.card : ℝ) * C ^ 2) := by field_simp [hh0.ne']
        _ ≤ hh * ((F.card : ℝ) * C ^ 2) :=
            mul_le_mul_of_nonneg_right hlen_cor (by positivity)
        _ = hh * (F.card : ℝ) * C ^ 2 := by ring
    have hLHS_int : Integrable (fun ω ↦
        |hh⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - hh), fE r ω) -
          ∫ s in Set.Icc (0 : ℝ) t, (S s ω).hilbertSchmidtNorm ^ 2|) P := by
      have h1 := (integral_steklov_norm_sq_wiener_le hβ hE htT hh0 hht).1
      have h2 : Integrable (fun ω ↦
          ∫ s in Set.Icc (0 : ℝ) t, (S s ω).hilbertSchmidtNorm ^ 2) P := by
        have h2' := integrable_setIntegral_Icc_le htT
          (hs_norm_sq_isStronglyProgressiveOn e hE.isStronglyProgressiveOn
            (fun s hs ω ↦ hE.isHilbertSchmidt hs ω))
          (fun _ _ _ ↦ sq_nonneg _) hE.ae_integrableOn_hilbertSchmidtNorm_sq
          hE.integrable_integral_hilbertSchmidtNorm_sq
        refine h2'.congr (Eventually.of_forall fun ω ↦
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
        simp only [S, Real.coe_toNNReal s hs.1]
      exact (h1.sub h2).abs
    have hterm_int (i : ℕ) (hi : i ∈ Finset.range n) :
        Integrable (fun ω ↦ F_int i ω + 2 * hh * (F.card : ℝ) * C ^ 2 + G_cor i ω) P :=
      (((hF_int_int i (Finset.mem_range.mp hi)).1).add (integrable_const _)).add
        (hG_cor_int i (Finset.mem_range.mp hi)).1
    have hRHS_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range n,
        (F_int i ω + 2 * hh * (F.card : ℝ) * C ^ 2 + G_cor i ω)) P :=
      integrable_finsetSum (Finset.range n) hterm_int
    refine (integral_mono hLHS_int hRHS_int hpt_bound).trans ?_
    rw [integral_finsetSum (Finset.range n) hterm_int]
    calc ∑ i ∈ Finset.range n, ∫ ω,
            (F_int i ω + 2 * hh * (F.card : ℝ) * C ^ 2 + G_cor i ω) ∂P
        ≤ ∑ _i ∈ Finset.range n, ((F.card : ℝ) ^ 2 * C ^ 2 *
            Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * hh * (t : ℝ)) +
            3 * hh * (F.card : ℝ) * C ^ 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          have h12 : Integrable (fun ω ↦ F_int i ω + 2 * hh * (F.card : ℝ) * C ^ 2) P :=
            (hF_int_int i hi').1.add (integrable_const _)
          rw [integral_add h12 (hG_cor_int i hi').1,
            integral_add (hF_int_int i hi').1 (integrable_const _),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
          linarith [(hF_int_int i hi').2, (hG_cor_int i hi').2]
      _ = (n : ℝ) * ((F.card : ℝ) ^ 2 * C ^ 2 *
            Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * hh * (t : ℝ)) +
          3 * hh * (F.card : ℝ) * C ^ 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hstep_bound ?_
  have hsqrt : Tendsto (fun m ↦
      Real.sqrt (2 * (2 * gaussianFourthMoment + 2) * h m * (t : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m ↦
        2 * (2 * gaussianFourthMoment + 2) * h m * (t : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hh_lim.const_mul (2 * (2 * gaussianFourthMoment + 2))).mul_const (t : ℝ)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hmul
  have hlin : Tendsto (fun m ↦ 3 * h m * (F.card : ℝ) * C ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((hh_lim.const_mul 3).mul_const (F.card : ℝ)).mul_const (C ^ 2)
  simpa only [mul_zero, add_zero] using
    ((hsqrt.const_mul ((F.card : ℝ) ^ 2 * C ^ 2)).add hlin).const_mul (n : ℝ)

/-- **CHECK 3A (`L¹(P)` Steklov quadratic-variation convergence)**: for any cylindrical
Hilbert–Schmidt Wiener integral `I` of `Φ` on `[0, T]` and any `t ≤ T`,
`E[|h_n⁻¹ ∫_0^{t - h_n} ‖I(r + h_n) - I(r)‖² dr - ∫_0^t ‖Φ_s‖_{HS}² ds|] → 0` as `h_n → 0⁺`. -/
theorem tendsto_steklov_norm_sq_wiener_L1
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {t : ℝ≥0} (htT : t ≤ T)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_lt : ∀ n, h n < (t : ℝ))
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω,
        |(h n)⁻¹ * (∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
            ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2) -
          ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2| ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B_I (ω : Ω) : ℝ := ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hBI_int : Integrable B_I P :=
    integrable_setIntegral_Icc_le htT
      (hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω))
      (fun _ _ _ ↦ sq_nonneg _) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq
  set E_Φ : ℝ := ∫ ω, B_I ω ∂P
  have hEΦ_nn : 0 ≤ E_Φ :=
    integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  let δ : ℝ := ε / (6 * (E_Φ + 1))
  have hδ : 0 < δ := by positivity
  have hδ_EΦ : δ * E_Φ < ε / 6 := by
    have h1 : E_Φ < E_Φ + 1 := lt_add_one E_Φ
    have hpos : (0 : ℝ) < 6 * (E_Φ + 1) := by positivity
    calc δ * E_Φ < δ * (E_Φ + 1) := mul_lt_mul_of_pos_left h1 hδ
      _ = ε / 6 := by dsimp only [δ]; field_simp [show E_Φ + 1 ≠ 0 by positivity]
  obtain ⟨nSeq, FSeq, τSeq, ΨSeq, hτ0, hτ, hΨm, hΨbd_ex, hΨ₂, hlim_step⟩ :=
    exists_hsStepApprox_tendsto e T hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  have hfac_pos : 0 < 1 + 1 / δ := by positivity
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hlim_step (ε / (6 * (1 + 1 / δ))) (by positivity)
  have herr_T : ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω - hsStepApprox e (FSeq m₀) (τSeq m₀) (ΨSeq m₀) (nSeq m₀) s ω
        ).hilbertSchmidtNorm ^ 2) ∂P < ε / (6 * (1 + 1 / δ)) := by
    have h0 := hm₀ m₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)] at h0
  obtain ⟨C₀, hC₀⟩ := hΨbd_ex m₀
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hΨbd : ∀ i < nSeq m₀, ∀ k ∈ FSeq m₀, ∀ ω, ‖ΨSeq m₀ i ω (e k)‖ ≤ C :=
    fun i hi k hk ω ↦ (hC₀ i hi k hk ω).trans (le_max_left _ _)
  let S (s : ℝ) (ω : Ω) : U →L[ℝ] H := hsStepApprox e (FSeq m₀) (τSeq m₀) (ΨSeq m₀) (nSeq m₀) s ω
  let E (u : ℝ≥0) (ω : Ω) : H :=
    cylindricalElemIntegral e β (fun i ↦ min (τSeq m₀ i) u) (ΨSeq m₀) (FSeq m₀) (nSeq m₀) ω
  have hE := isCylindricalHSWienerIntegral_cylindricalElemIntegral hβ e T
    (hτ m₀).monotoneOn (hΨm m₀) (hΨ₂ m₀)
  have hIE := hI.sub hβ hE
  have herr_t : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - S s ω).hilbertSchmidtNorm ^ 2) ∂P < ε / (6 * (1 + 1 / δ)) :=
    (integral_hs_diff_Icc_le e T hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m₀).monotoneOn (hΨm m₀) (hΨ₂ m₀)
      htT).trans_lt herr_T
  let B_E (ω : Ω) : ℝ := ∫ s in Set.Icc (0 : ℝ) t, (S s ω).hilbertSchmidtNorm ^ 2
  have hBE_int : Integrable B_E P := by
    have h := integrable_setIntegral_Icc_le htT
      (hs_norm_sq_isStronglyProgressiveOn e hE.isStronglyProgressiveOn
        (fun s hs ω ↦ hE.isHilbertSchmidt hs ω))
      (fun _ _ _ ↦ sq_nonneg _) hE.ae_integrableOn_hilbertSchmidtNorm_sq
      hE.integrable_integral_hilbertSchmidtNorm_sq
    exact h.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        simp only [S, Real.coe_toNNReal s hs.1])
  have hdiff_B : ∫ ω, |B_E ω - B_I ω| ∂P < ε / 3 := by
    have hdiff_int := integrable_hs_sub_step_norm_sq e T hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m₀).monotoneOn (hΨm m₀) (hΨ₂ m₀)
    have hdiff_t_int : Integrable (fun ω ↦
        ∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω - S s ω).hilbertSchmidtNorm ^ 2) P := by
      have h := integrable_setIntegral_Icc_le htT
        (hs_norm_sq_isStronglyProgressiveOn e hIE.isStronglyProgressiveOn
          (fun s hs ω ↦ hIE.isHilbertSchmidt hs ω))
        (fun _ _ _ ↦ sq_nonneg _) hIE.ae_integrableOn_hilbertSchmidtNorm_sq
        hIE.integrable_integral_hilbertSchmidtNorm_sq
      exact h.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          simp only [S, Real.coe_toNNReal s hs.1])
    have hpt_B : ∀ᵐ ω ∂P, |B_E ω - B_I ω| ≤
        δ * B_I ω + (1 + 1 / δ) * ∫ s in Set.Icc (0 : ℝ) t,
          (Φ s.toNNReal ω - S s ω).hilbertSchmidtNorm ^ 2 := by
      have hS_ae := (integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e (T := T) le_rfl
        (hτ m₀).monotoneOn (hΨm m₀) (hΨ₂ m₀)).1
      filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq, Eventually.of_forall hS_ae,
        hdiff_int.1] with ω hωI hωS hωD
      have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr htT)
      rw [abs_sub_comm]
      dsimp only [B_I, B_E]
      rw [← integral_sub (hωI.mono_set hsub_t) (hωS.mono_set hsub_t),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hωI.mono_set hsub_t).const_mul δ)
          ((hωD.mono_set hsub_t).const_mul (1 + 1 / δ))]
      refine abs_integral_le_integral_abs.trans
        (setIntegral_mono_on ((hωI.mono_set hsub_t).sub (hωS.mono_set hsub_t)).abs
          (((hωI.mono_set hsub_t).const_mul δ).add ((hωD.mono_set hsub_t).const_mul (1 + 1 / δ)))
          measurableSet_Icc fun s hs ↦ ?_)
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hsub_t hs).2
      exact abs_sq_sub_sq_le_young (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (abs_hilbertSchmidtNorm_sub_le (hI.isHilbertSchmidt hsT ω)
          (isHilbertSchmidt_hsStepApprox e (FSeq m₀) (τSeq m₀) (ΨSeq m₀) (nSeq m₀) s ω)) hδ
    have hle := integral_mono_ae (hBE_int.sub hBI_int).abs
      ((hBI_int.const_mul δ).add (hdiff_t_int.const_mul (1 + 1 / δ))) hpt_B
    simp only [Pi.add_apply, Pi.sub_apply] at hle
    rw [integral_add (hBI_int.const_mul δ) (hdiff_t_int.const_mul (1 + 1 / δ)),
      integral_const_mul, integral_const_mul] at hle
    have h2 : (1 + 1 / δ) * ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω - S s ω).hilbertSchmidtNorm ^ 2) ∂P < ε / 6 := by
      have hmul := mul_lt_mul_of_pos_left herr_t hfac_pos
      calc (1 + 1 / δ) * ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
              (Φ s.toNNReal ω - S s ω).hilbertSchmidtNorm ^ 2) ∂P
          < (1 + 1 / δ) * (ε / (6 * (1 + 1 / δ))) := hmul
        _ = ε / 6 := by field_simp [hfac_pos.ne']
    linarith
  have helem_lim := tendsto_steklov_norm_sq_elem_L1 hβ (hτ0 m₀) (hτ m₀).monotoneOn
    (hΨm m₀) hΨbd hC_nn (hΨ₂ m₀) htT hh_pos hh_lt hh_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp helem_lim (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let A_I (ω : Ω) : ℝ := (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
    ‖I (r + h n).toNNReal ω - I r.toNNReal ω‖ ^ 2
  let A_E (ω : Ω) : ℝ := (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
    ‖E (r + h n).toNNReal ω - E r.toNNReal ω‖ ^ 2
  let A_D (ω : Ω) : ℝ := (h n)⁻¹ * ∫ r in Set.Icc (0 : ℝ) ((t : ℝ) - h n),
    ‖(I (r + h n).toNNReal ω - E (r + h n).toNNReal ω) - (I r.toNNReal ω - E r.toNNReal ω)‖ ^ 2
  have hAI := integral_steklov_norm_sq_wiener_le hβ hI htT (hh_pos n) (hh_lt n)
  have hAE := integral_steklov_norm_sq_wiener_le hβ hE htT (hh_pos n) (hh_lt n)
  have hAD := integral_steklov_norm_sq_wiener_le hβ hIE htT (hh_pos n) (hh_lt n)
  have hdiff_A : ∫ ω, |A_I ω - A_E ω| ∂P < ε / 3 := by
    have hpt_A (ω : Ω) : |A_I ω - A_E ω| ≤ δ * A_I ω + (1 + 1 / δ) * A_D ω := by
      have hcont_f (J : ℝ≥0 → Ω → H) (hJc : ContinuousOn (fun u ↦ J u ω) (Set.Iic T)) :
          IntegrableOn (fun r : ℝ ↦ ‖J (r + h n).toNNReal ω - J r.toNNReal ω‖ ^ 2)
            (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) := by
        have h1 : ContinuousOn (fun r : ℝ ↦ J (r + h n).toNNReal ω)
            (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
          hJc.comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const)).continuousOn
            fun r hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2])).trans htT
        have h2 : ContinuousOn (fun r : ℝ ↦ J r.toNNReal ω) (Set.Icc (0 : ℝ) ((t : ℝ) - h n)) :=
          hJc.comp continuous_real_toNNReal.continuousOn
            fun r hr ↦ (Real.toNNReal_le_iff_le_coe.mpr (by linarith [hr.2, hh_pos n])).trans htT
        exact (((continuous_pow 2).comp continuous_norm).comp_continuousOn
          (h1.sub h2)).integrableOn_Icc
      have hiI := hcont_f I (hI.hasContinuousSupMoment.continuousOn_path ω)
      have hiE := hcont_f E (hE.hasContinuousSupMoment.continuousOn_path ω)
      have hiD := hcont_f (fun u ω ↦ I u ω - E u ω)
        (hIE.hasContinuousSupMoment.continuousOn_path ω)
      dsimp only [A_I, A_E, A_D]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (hh_pos n)),
        ← integral_sub hiI hiE, ← mul_assoc, ← mul_assoc,
        mul_comm δ (h n)⁻¹, mul_comm (1 + 1 / δ) (h n)⁻¹,
        mul_assoc (h n)⁻¹, mul_assoc (h n)⁻¹, ← mul_add,
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hiI.const_mul δ) (hiD.const_mul (1 + 1 / δ))]
      refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
        (setIntegral_mono_on (hiI.sub hiE).abs ((hiI.const_mul δ).add (hiD.const_mul (1 + 1 / δ)))
          measurableSet_Icc fun r _ ↦ ?_)) (inv_nonneg.mpr (hh_pos n).le)
      have hdiff_eq : (I (r + h n).toNNReal ω - I r.toNNReal ω) -
          (E (r + h n).toNNReal ω - E r.toNNReal ω) =
          (I (r + h n).toNNReal ω - E (r + h n).toNNReal ω) -
            (I r.toNNReal ω - E r.toNNReal ω) := by abel
      exact abs_sq_sub_sq_le_young (norm_nonneg _) (norm_nonneg _)
        (hdiff_eq ▸ abs_norm_sub_norm_le _ _) hδ
    have hAIE : Integrable (fun ω ↦ |A_I ω - A_E ω|) P := (hAI.1.sub hAE.1).abs
    have hAI_m : Integrable (fun ω ↦ δ * A_I ω) P := hAI.1.const_mul δ
    have hAD_m : Integrable (fun ω ↦ (1 + 1 / δ) * A_D ω) P := hAD.1.const_mul (1 + 1 / δ)
    have hle := integral_mono hAIE (hAI_m.add hAD_m) hpt_A
    simp only [Pi.add_apply] at hle
    rw [integral_add hAI_m hAD_m, integral_const_mul δ A_I,
      integral_const_mul (1 + 1 / δ) A_D] at hle
    have hAD_eq : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (Φ s.toNNReal ω - S (s.toNNReal : ℝ) ω).hilbertSchmidtNorm ^ 2) ∂P =
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω - S s ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          simp only [Real.coe_toNNReal s hs.1])
    have hAD_lt : (1 + 1 / δ) * ∫ ω, A_D ω ∂P < ε / 6 := by
      have h1 : ∫ ω, A_D ω ∂P < ε / (6 * (1 + 1 / δ)) := hAD.2.trans_lt (hAD_eq.symm ▸ herr_t)
      calc (1 + 1 / δ) * ∫ ω, A_D ω ∂P
          < (1 + 1 / δ) * (ε / (6 * (1 + 1 / δ))) := mul_lt_mul_of_pos_left h1 hfac_pos
        _ = ε / 6 := by field_simp [hfac_pos.ne']
    have hAI_lt : δ * ∫ ω, A_I ω ∂P < ε / 6 :=
      (mul_le_mul_of_nonneg_left hAI.2 hδ.le).trans_lt hδ_EΦ
    linarith
  have hmid_lt : ∫ ω, |A_E ω - B_E ω| ∂P < ε / 3 := by
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have htri (ω : Ω) : |A_I ω - B_I ω| ≤ |A_I ω - A_E ω| + |A_E ω - B_E ω| + |B_E ω - B_I ω| := by
    have h1 : |A_I ω - B_I ω| ≤ |A_I ω - A_E ω| + |A_E ω - B_I ω| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (A_I ω - A_E ω) (A_E ω - B_I ω)
    have h2 : |A_E ω - B_I ω| ≤ |A_E ω - B_E ω| + |B_E ω - B_I ω| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (A_E ω - B_E ω) (B_E ω - B_I ω)
    linarith
  have hi0 : Integrable (fun ω ↦ |A_I ω - B_I ω|) P := (hAI.1.sub hBI_int).abs
  have hi1 : Integrable (fun ω ↦ |A_I ω - A_E ω|) P := (hAI.1.sub hAE.1).abs
  have hi2 : Integrable (fun ω ↦ |A_E ω - B_E ω|) P := (hAE.1.sub hBE_int).abs
  have hi3 : Integrable (fun ω ↦ |B_E ω - B_I ω|) P := (hBE_int.sub hBI_int).abs
  have hi12 : Integrable (fun ω ↦ |A_I ω - A_E ω| + |A_E ω - B_E ω|) P := hi1.add hi2
  have hsum_le := integral_mono hi0 (hi12.add hi3) htri
  simp only [Pi.add_apply] at hsum_le
  rw [integral_add hi12 hi3, integral_add hi1 hi2] at hsum_le
  linarith

end SteklovWienerQuadVar

end ProbabilityTheory
