module

public import PaperLib.Analysis.ODE.ControlBarrier

import PaperLib.Dynamics.HybridSystem.Stability

/-!
# Class $\mathcal{K}_{\infty}$ Sandwich Bounds and Nonlinear Comparison Decay

Quantitative Lyapunov comparison theory for autonomous and nonautonomous differential inequalities:

1. **Class $\mathcal{K}_{\infty}$ lower smoothing and proper-space sandwich bounds**:
   - `ODE.exists_isClassKInf_le`: every monotone function `g : ℝ → ℝ` on `[0, ∞)` with `g 0 = 0`,
     `0 < g u` for `0 < u`, and `Tendsto g atTop atTop` dominates an `ODE.IsClassKInf` function
     `ψ` via the integral average `(2 / u) * ∫ t in (u / 2)..u, (t / (1 + t)) * g t`.
   - `ODE.exists_isClassKInf_bounds_of_posDef_proper`: every continuous, positive definite, radially
     unbounded function `W : E → ℝ` on a proper real normed space `E` satisfies
     `α₁ ‖x‖ ≤ W x ≤ α₂ ‖x‖` for two `ODE.IsClassKInf` functions `α₁, α₂`.
2. **Khalil nonlinear comparison principle**:
   - `ODE.exists_isClassKL_le_of_hasDerivWithinAt_le_neg_isClassK`: for every class-$\mathcal{K}$
     dissipation rate `α`, there exists a class-$\mathcal{KL}$ function `β` such that every
     continuous nonnegative function `V` on `[0, ∞)` satisfying `HasDerivWithinAt V d (Ici t) t`
     with `d ≤ -α (V t)` for all `0 ≤ t` obeys `V t ≤ β (V 0) t` for all `0 ≤ t`.
3. **Active and sharpness witnesses**:
   - `ODE.exists_rationalDecay_classKL_witness`: active algebraic decay witness `V t = (1 + t)⁻¹`
     under `α r = r ^ 2` with explicit rational class-$\mathcal{KL}$ envelope
     `β r t = r / (1 + r * t)`.
   - `ODE.not_tendsto_zero_of_zero_dissipation`: sharpness witness `V t = 1` showing that zero
     dissipation `HasDerivWithinAt V 0 (Ici t) t` does not imply convergence to `0`.

## Main declarations

- `ODE.exists_isClassKInf_le`
- `ODE.exists_isClassKInf_bounds_of_posDef_proper`
- `ODE.exists_isClassKL_le_of_hasDerivWithinAt_le_neg_isClassK`
- `ODE.exists_rationalDecay_classKL_witness`
- `ODE.not_tendsto_zero_of_zero_dissipation`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace ODE

/-! ## 1. Class $\mathcal{K}_{\infty}$ Lower Smoothing and Sandwich Bounds -/

section SandwichBounds

private lemma exists_norm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {r : ℝ} (hr : 0 ≤ r) : ∃ x : E, ‖x‖ = r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨(r / ‖v‖) • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hv_pos.le), div_mul_cancel₀ r hv_pos.ne']

/-- **Khalil class-$\mathcal{K}_\infty$ lower smoothing lemma**: every monotone nondecreasing
function `g : ℝ → ℝ` on `[0, ∞)` with `g 0 = 0`, `0 < g u` for `0 < u`, and
`Tendsto g atTop atTop` bounds an `ODE.IsClassKInf` function `ψ` from above on `[0, ∞)`. -/
theorem exists_isClassKInf_le {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_zero : g 0 = 0) (hg_pos : ∀ u : ℝ, 0 < u → 0 < g u)
    (hg_top : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∃ ψ : ℝ → ℝ, IsClassKInf ψ ∧ ∀ u : ℝ, 0 ≤ u → ψ u ≤ g u := by
  let gTilde : ℝ → ℝ := fun u ↦ (u / (1 + u)) * g u
  let ψ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else (2 / u) * ∫ t in (u / 2)..u, gTilde t
  have hg_nonneg : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ g u := fun hu ↦
    hg_zero ▸ hg_mono le_rfl hu hu
  have hgTilde_zero : gTilde 0 = 0 := by simp [gTilde, hg_zero]
  have hgTilde_le : ∀ {u : ℝ}, 0 ≤ u → gTilde u ≤ g u := fun {u} hu ↦
    mul_le_of_le_one_left (hg_nonneg hu) (div_le_one_of_le₀ (by linarith) (by linarith))
  have hgTilde_strictMono : StrictMonoOn gTilde (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := mem_Ici.mp ha
    have hb0 : 0 ≤ b := mem_Ici.mp hb
    have hb_pos : 0 < b := lt_of_le_of_lt ha0 hab
    have hfrac : a / (1 + a) < b / (1 + b) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rw [hgTilde_zero]
      exact mul_pos (div_pos hb_pos (by linarith)) (hg_pos b hb_pos)
    · have h1 : (a / (1 + a)) * g a < (b / (1 + b)) * g a :=
        mul_lt_mul_of_pos_right hfrac (hg_pos a ha_pos)
      have h2 : (b / (1 + b)) * g a ≤ (b / (1 + b)) * g b :=
        mul_le_mul_of_nonneg_left (hg_mono ha hb hab.le) (div_nonneg hb_pos.le (by linarith))
      exact h1.trans_le h2
  have hgTilde_mono : MonotoneOn gTilde (Set.Ici 0) := hgTilde_strictMono.monotoneOn
  have hgTilde_nonneg : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ gTilde u := fun hu ↦
    hgTilde_zero ▸ hgTilde_mono le_rfl hu hu
  have hgTilde_top : Tendsto gTilde atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hg_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have h12 : (1 / 2 : ℝ) ≤ u / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact mul_le_mul_of_nonneg_right h12 (hg_nonneg (zero_le_one.trans hu))
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  have hψ_pos_eq : ∀ {u : ℝ}, 0 < u → ψ u = (2 / u) * ∫ t in (u / 2)..u, gTilde t :=
    fun hu ↦ by simp [ψ, not_le.mpr hu]
  have hψ_scaled : ∀ {u : ℝ}, 0 < u → ψ u = 2 * ∫ s in (1 / 2 : ℝ)..1, gTilde (s * u) := by
    intro u hu
    rw [hψ_pos_eq hu]
    have hcomp := intervalIntegral.integral_comp_mul_right gTilde hu.ne' (a := (1 / 2 : ℝ)) (b := 1)
    simp only [smul_eq_mul, one_mul] at hcomp
    rw [show (1 / 2 : ℝ) * u = u / 2 by ring] at hcomp
    rw [hcomp]
    ring
  have hint_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      IntervalIntegrable gTilde volume a b := fun ha hab ↦
    (hgTilde_mono.mono fun _ hx ↦ ha.trans (uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hψ_bounds : ∀ {u : ℝ}, 0 < u → gTilde (u / 2) ≤ ψ u ∧ ψ u ≤ gTilde u := by
    intro u hu
    rw [hψ_scaled hu]
    have hle12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hmono_s : MonotoneOn (fun s ↦ gTilde (s * u)) (uIcc (1 / 2 : ℝ) 1) := by
      intro a ha b hb hab
      rw [uIcc_of_le hle12] at ha hb
      have ha0 : 0 ≤ a := by linarith [(mem_Icc.mp ha).1]
      have hb0 : 0 ≤ b := by linarith [(mem_Icc.mp hb).1]
      exact hgTilde_mono (mul_nonneg ha0 hu.le) (mul_nonneg hb0 hu.le)
        (mul_le_mul_of_nonneg_right hab hu.le)
    have hlo : ∫ _ in (1 / 2 : ℝ)..1, gTilde (u / 2) ≤
        ∫ s in (1 / 2 : ℝ)..1, gTilde (s * u) := by
      refine intervalIntegral.integral_mono_on hle12 intervalIntegrable_const
        hmono_s.intervalIntegrable fun s hs ↦ ?_
      have hs1 : 1 / 2 ≤ s := (mem_Icc.mp hs).1
      have hmul : u / 2 ≤ s * u := by
        calc u / 2 = (1 / 2 : ℝ) * u := by ring
          _ ≤ s * u := mul_le_mul_of_nonneg_right hs1 hu.le
      exact hgTilde_mono (div_nonneg hu.le zero_le_two) (mul_nonneg (by linarith) hu.le) hmul
    have hhi : ∫ s in (1 / 2 : ℝ)..1, gTilde (s * u) ≤
        ∫ _ in (1 / 2 : ℝ)..1, gTilde u := by
      refine intervalIntegral.integral_mono_on hle12 hmono_s.intervalIntegrable
        intervalIntegrable_const fun s hs ↦ ?_
      have hs1 : 1 / 2 ≤ s := (mem_Icc.mp hs).1
      have hs2 : s ≤ 1 := (mem_Icc.mp hs).2
      have hmul : s * u ≤ u := by
        calc s * u ≤ 1 * u := mul_le_mul_of_nonneg_right hs2 hu.le
          _ = u := one_mul u
      exact hgTilde_mono (mul_nonneg (by linarith) hu.le) hu.le hmul
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) := by
    let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, gTilde t
    have hF_cont : ContinuousOn F (Set.Ici 0) := by
      intro x₀ hx₀
      have hx₀_nonneg : 0 ≤ x₀ := mem_Ici.mp hx₀
      have h0x : (0 : ℝ) ≤ x₀ + 1 := by linarith
      have hint_uIcc : IntegrableOn gTilde (uIcc 0 (x₀ + 1)) volume :=
        (hgTilde_mono.mono fun _ hx ↦
          le_rfl.trans (uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact isCompact_uIcc
      have hcont : ContinuousOn F (Icc 0 (x₀ + 1)) := by
        simpa [uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
      have hmem : Icc 0 (x₀ + 1) ∈ 𝓝[Set.Ici 0] x₀ :=
        mem_nhdsWithin.mpr ⟨Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
          fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
      exact (hcont x₀ ⟨hx₀_nonneg, by linarith⟩).mono_of_mem_nhdsWithin hmem
    intro u₀ hu₀
    rcases eq_or_lt_of_le (mem_Ici.mp hu₀) with rfl | hu₀_pos
    · rw [ContinuousWithinAt, hψ_zero]
      have hlim_id : Tendsto (fun u : ℝ ↦ u * g 1) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
          nhdsWithin_le_nhds).mul_const (g 1)
      have hlim_pos : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ hlim_id
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have hu_pos : 0 < u := mem_Ioi.mp hu
          exact (hgTilde_nonneg (by positivity)).trans (hψ_bounds hu_pos).1
        · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
          have hu1 : 0 < u := (mem_Ioc.mp hu).1
          have hu2 : u ≤ 1 := (mem_Ioc.mp hu).2
          have h1 : ψ u ≤ gTilde u := (hψ_bounds hu1).2
          have h2 : gTilde u ≤ u * g 1 := by
            dsimp only [gTilde]
            have hfrac : u / (1 + u) ≤ u := div_le_self hu1.le (by linarith)
            exact mul_le_mul hfrac (hg_mono hu1.le zero_le_one hu2) (hg_nonneg hu1.le) hu1.le
          exact h1.trans h2
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
      refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
      rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hu_pos
      · simpa [hψ_zero] using hε
      · exact hball hu_pos hdist
    · have hnbhd : Ioi 0 ∈ 𝓝[Set.Ici 0] u₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu₀_pos)
      have hF_at : ContinuousAt F (u₀ / 2) :=
        (hF_cont (u₀ / 2) (div_nonneg hu₀_pos.le zero_le_two)).continuousAt
          (Ici_mem_nhds (div_pos hu₀_pos zero_lt_two))
      have hF2 : ContinuousWithinAt (fun u ↦ F (u / 2)) (Ioi 0) u₀ :=
        ContinuousWithinAt.comp (g := F) (f := fun u : ℝ ↦ u / 2)
          hF_at.continuousWithinAt (continuous_id.div_const 2).continuousWithinAt
          (mapsTo_univ _ _)
      have hcont_pos : ContinuousWithinAt (fun u ↦ (2 / u) * (F u - F (u / 2))) (Ioi 0) u₀ :=
        (continuousWithinAt_const.div continuousWithinAt_id hu₀_pos.ne').mul
          ((hF_cont u₀ hu₀).mono Ioi_subset_Ici_self |>.sub hF2)
      have hF_sub : ∀ {u : ℝ}, 0 < u → F u - F (u / 2) = ∫ t in (u / 2)..u, gTilde t :=
        fun hu ↦ sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
          (hint_Icc le_rfl (by linarith)) (hint_Icc (by linarith) (by linarith))).symm)
      refine (hcont_pos.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
        ?_).mono_of_mem_nhdsWithin hnbhd
      · have hu_pos : 0 < u := mem_Ioi.mp hu
        dsimp only
        rw [hF_sub hu_pos, hψ_pos_eq hu_pos]
      · rw [hF_sub hu₀_pos, hψ_pos_eq hu₀_pos]
  have hψ_strictMono : StrictMonoOn ψ (Set.Ici 0) := by
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    rcases eq_or_lt_of_le (mem_Ici.mp hu₁) with rfl | hu₁_pos
    · have hu₂_half : 0 < u₂ / 2 := half_pos hu₁₂
      rw [hψ_zero]
      exact (hgTilde_zero ▸ hgTilde_strictMono le_rfl hu₂_half.le hu₂_half).trans_le
        (hψ_bounds hu₁₂).1
    · have hu₂_pos : 0 < u₂ := hu₁_pos.trans hu₁₂
      rw [hψ_scaled hu₁_pos, hψ_scaled hu₂_pos]
      have hle12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      have hmono₁ : MonotoneOn (fun s ↦ gTilde (s * u₁)) (uIcc (1 / 2 : ℝ) 1) := by
        intro a ha b hb hab
        rw [uIcc_of_le hle12] at ha hb
        have ha0 : 0 ≤ a := by linarith [(mem_Icc.mp ha).1]
        have hb0 : 0 ≤ b := by linarith [(mem_Icc.mp hb).1]
        exact hgTilde_mono (mul_nonneg ha0 hu₁_pos.le) (mul_nonneg hb0 hu₁_pos.le)
          (mul_le_mul_of_nonneg_right hab hu₁_pos.le)
      have hmono₂ : MonotoneOn (fun s ↦ gTilde (s * u₂)) (uIcc (1 / 2 : ℝ) 1) := by
        intro a ha b hb hab
        rw [uIcc_of_le hle12] at ha hb
        have ha0 : 0 ≤ a := by linarith [(mem_Icc.mp ha).1]
        have hb0 : 0 ≤ b := by linarith [(mem_Icc.mp hb).1]
        exact hgTilde_mono (mul_nonneg ha0 hu₂_pos.le) (mul_nonneg hb0 hu₂_pos.le)
          (mul_le_mul_of_nonneg_right hab hu₂_pos.le)
      have hint₁ : IntegrableOn (fun s ↦ gTilde (s * u₁)) (Ioc (1 / 2 : ℝ) 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle12).mp hmono₁.intervalIntegrable
      have hint₂ : IntegrableOn (fun s ↦ gTilde (s * u₂)) (Ioc (1 / 2 : ℝ) 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle12).mp hmono₂.intervalIntegrable
      have hdiff_pos : 0 < ∫ s in Ioc (1 / 2 : ℝ) 1, (gTilde (s * u₂) - gTilde (s * u₁)) := by
        change 0 < ∫ s in Ioc (1 / 2 : ℝ) 1,
          ((fun x ↦ gTilde (x * u₂)) - (fun x ↦ gTilde (x * u₁))) s
        rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint₂.sub hint₁)]
        · have hsub_supp : Ioc (1 / 2 : ℝ) 1 ⊆
              Function.support ((fun x ↦ gTilde (x * u₂)) - (fun x ↦ gTilde (x * u₁))) ∩
                Ioc (1 / 2 : ℝ) 1 := fun s hs ↦ by
            have hs_pos : 0 < s := by linarith [(mem_Ioc.mp hs).1]
            exact ⟨sub_ne_zero.mpr (hgTilde_strictMono (mul_nonneg hs_pos.le hu₁_pos.le)
              (mul_nonneg hs_pos.le hu₂_pos.le) (mul_lt_mul_of_pos_left hu₁₂ hs_pos)).ne', hs⟩
          have hvol : 0 < volume (Ioc (1 / 2 : ℝ) 1) := by
            rw [Real.volume_Ioc, ENNReal.ofReal_pos]
            norm_num
          exact hvol.trans_le (measure_mono hsub_supp)
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
          have hs_pos : 0 < s := by linarith [(mem_Ioc.mp hs).1]
          exact sub_nonneg.mpr (hgTilde_strictMono (mul_nonneg hs_pos.le hu₁_pos.le)
            (mul_nonneg hs_pos.le hu₂_pos.le) (mul_lt_mul_of_pos_left hu₁₂ hs_pos)).le
      rw [integral_sub hint₂ hint₁, ← intervalIntegral.integral_of_le hle12,
        ← intervalIntegral.integral_of_le hle12] at hdiff_pos
      linarith
  have hψ_top : Tendsto ψ atTop atTop := by
    have hdiv : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun u hu ↦ by linarith⟩
    refine tendsto_atTop_mono' atTop ?_ (hgTilde_top.comp hdiv)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (hψ_bounds hu).1
  refine ⟨ψ, ⟨⟨hψ_cont, hψ_zero, hψ_strictMono⟩, hψ_top⟩, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [hψ_zero, hg_zero]
  · exact (hψ_bounds hu_pos).2.trans (hgTilde_le hu)

/-- **Khalil class-$\mathcal{K}_\infty$ sandwich theorem on proper normed spaces**: every
continuous, positive definite, radially unbounded function `W : E → ℝ` on a proper real normed
space `E` is sandwiched between two `ODE.IsClassKInf` functions `α₁ ‖x‖ ≤ W x ≤ α₂ ‖x‖`. -/
theorem exists_isClassKInf_bounds_of_posDef_proper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {W : E → ℝ} (hW_cont : Continuous W)
    (hW_zero : W 0 = 0) (hW_pos : ∀ x : E, x ≠ 0 → 0 < W x)
    (hW_proper : ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ W x) :
    ∃ α₁ α₂ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧
      ∀ x : E, α₁ ‖x‖ ≤ W x ∧ W x ≤ α₂ ‖x‖ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨id, id, isClassKInf_id, isClassKInf_id, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0, hW_zero]
  · have hW_nonneg : ∀ x : E, 0 ≤ W x := fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx
      · exact hW_zero.symm.le
      · exact (hW_pos x hx).le
    let S_lo : ℝ → Set ℝ := fun u ↦ {y : ℝ | ∃ x : E, u ≤ ‖x‖ ∧ W x = y}
    let g : ℝ → ℝ := fun u ↦ sInf (S_lo u)
    have hg_ne : ∀ u : ℝ, (S_lo u).Nonempty := fun u ↦ by
      obtain ⟨x, hx⟩ := exists_norm_eq (E := E) (le_max_right u 0)
      exact ⟨W x, x, (le_max_left u 0).trans_eq hx.symm, rfl⟩
    have hg_bdd : ∀ u : ℝ, BddBelow (S_lo u) := fun _ ↦
      ⟨0, by rintro y ⟨x, _, rfl⟩; exact hW_nonneg x⟩
    have hg_mono : MonotoneOn g (Set.Ici 0) := fun u₁ _ u₂ _ hu ↦
      csInf_le_csInf (hg_bdd u₁) (hg_ne u₂) fun y ⟨x, hx, heq⟩ ↦ ⟨x, hu.trans hx, heq⟩
    have hg_zero : g 0 = 0 := le_antisymm
      (csInf_le (hg_bdd 0) ⟨0, by simp, hW_zero⟩)
      (le_csInf (hg_ne 0) fun y ⟨x, _, heq⟩ ↦ heq ▸ hW_nonneg x)
    have hg_pos : ∀ u : ℝ, 0 < u → 0 < g u := fun u hu ↦ by
      obtain ⟨x₀, hx₀⟩ := exists_norm_eq (E := E) hu.le
      obtain ⟨R₀, hR₀⟩ := hW_proper (W x₀ + 1)
      let R : ℝ := max u R₀
      let K : Set E := {x : E | u ≤ ‖x‖ ∧ ‖x‖ ≤ R}
      have hK_eq : K = (norm ⁻¹' Set.Ici u) ∩ closedBall (0 : E) R := by
        ext x; simp [K]
      have hK_comp : IsCompact K := by
        rw [hK_eq]
        exact (isCompact_closedBall (0 : E) R).inter_left (isClosed_Ici.preimage continuous_norm)
      have hx₀K : x₀ ∈ K := ⟨hx₀.ge, hx₀.le.trans (le_max_left u R₀)⟩
      obtain ⟨xStar, hxStarK, hmin⟩ := hK_comp.exists_isMinOn ⟨x₀, hx₀K⟩ hW_cont.continuousOn
      have hxStar_ne : xStar ≠ 0 := by
        intro h0
        have hnorm : ‖xStar‖ = 0 := by simp [h0]
        linarith [hxStarK.1]
      have hW_lb : W xStar ≤ g u := by
        refine le_csInf (hg_ne u) fun y ⟨x, hxu, heq⟩ ↦ ?_
        rw [← heq]
        rcases le_or_gt ‖x‖ R with hxR | hxR
        · exact hmin ⟨hxu, hxR⟩
        · exact (hmin hx₀K).trans ((by linarith : W x₀ ≤ W x₀ + 1).trans
            (hR₀ x ((le_max_right u R₀).trans hxR.le)))
      exact (hW_pos xStar hxStar_ne).trans_le hW_lb
    have hg_top : Tendsto g atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun M ↦ ?_
      obtain ⟨R, hR⟩ := hW_proper M
      refine ⟨max R 0, fun u hu ↦ le_csInf (hg_ne u) fun y ⟨x, hxu, heq⟩ ↦ ?_⟩
      rw [← heq]
      exact hR x ((le_max_left R 0).trans (hu.trans hxu))
    obtain ⟨α₁, hα₁, hα₁_le⟩ := exists_isClassKInf_le hg_mono hg_zero hg_pos hg_top
    let h : ℝ → ℝ := fun u ↦ sSup (W '' closedBall (0 : E) u)
    have hh_ne : ∀ {u : ℝ}, 0 ≤ u → (W '' closedBall (0 : E) u).Nonempty := fun hu ↦
      ⟨W 0, 0, mem_closedBall_zero_iff.mpr (by simpa using hu), rfl⟩
    have hh_bdd : ∀ u : ℝ, BddAbove (W '' closedBall (0 : E) u) := fun u ↦
      ((isCompact_closedBall (0 : E) u).image hW_cont).bddAbove
    have hh_mono : MonotoneOn h (Set.Ici 0) := fun u₁ hu₁ _ _ hu ↦
      csSup_le_csSup (hh_bdd _) (hh_ne (mem_Ici.mp hu₁))
        (image_mono (closedBall_subset_closedBall hu))
    have hh_zero : h 0 = 0 := by
      simp [h, closedBall_zero, hW_zero]
    have hh_tendsto_zero : Tendsto h (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp hW_cont.continuousAt (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hu_lt : u < δ := by
        have h1 : |u - 0| < δ := by simpa [Real.dist_eq] using hdist
        rwa [sub_zero, abs_of_nonneg hu_pos.le] at h1
      have hhu_nonneg : 0 ≤ h u := hW_zero ▸
        le_csSup (hh_bdd u) ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hu_pos.le), rfl⟩
      have hhu_le : h u ≤ ε / 2 := by
        refine csSup_le (hh_ne hu_pos.le) fun y ⟨x, hx, heq⟩ ↦ ?_
        rw [← heq]
        have hx_dist : dist x 0 < δ := (mem_closedBall.mp hx).trans_lt hu_lt
        have hW_dist : dist (W x) (W 0) < ε / 2 := hball hx_dist
        rw [Real.dist_eq, hW_zero, sub_zero, abs_of_nonneg (hW_nonneg x)] at hW_dist
        exact hW_dist.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hhu_nonneg]
      linarith
    have hh_top : Tendsto h atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun M ↦ ?_
      obtain ⟨R, hR⟩ := hW_proper M
      let R' : ℝ := max R 0
      refine ⟨R', fun u hu ↦ ?_⟩
      obtain ⟨x, hx⟩ := exists_norm_eq (E := E) (le_max_right R 0)
      have hx_mem : x ∈ closedBall (0 : E) u :=
        mem_closedBall_zero_iff.mpr (hx.le.trans hu)
      exact (hR x ((le_max_left R 0).trans_eq hx.symm)).trans (le_csSup (hh_bdd u) ⟨x, hx_mem, rfl⟩)
    let S_inv : ℝ → Set ℝ := fun y ↦ {u : ℝ | 0 ≤ u ∧ y ≤ h u}
    let k : ℝ → ℝ := fun y ↦ sInf (S_inv y)
    have hk_ne : ∀ y : ℝ, (S_inv y).Nonempty := fun y ↦ by
      obtain ⟨R, hR⟩ := eventually_atTop.mp (hh_top.eventually_ge_atTop y)
      exact ⟨max R 0, le_max_right R 0, hR (max R 0) (le_max_left R 0)⟩
    have hk_bdd : ∀ y : ℝ, BddBelow (S_inv y) := fun _ ↦ ⟨0, fun _ hu ↦ hu.1⟩
    have hk_mono : MonotoneOn k (Set.Ici 0) := fun y₁ _ y₂ _ hy ↦
      csInf_le_csInf (hk_bdd y₁) (hk_ne y₂) fun u hu ↦ ⟨hu.1, hy.trans hu.2⟩
    have hk_zero : k 0 = 0 := le_antisymm
      (csInf_le (hk_bdd 0) ⟨le_rfl, hh_zero.symm.le⟩)
      (le_csInf (hk_ne 0) fun _ hu ↦ hu.1)
    have hk_pos : ∀ y : ℝ, 0 < y → 0 < k y := fun y hy ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hh_tendsto_zero y hy
      refine hδ.trans_le (le_csInf (hk_ne y) fun u hu ↦ ?_)
      by_contra hnot
      have hu_lt : u < δ := lt_of_not_ge hnot
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · linarith [hh_zero, hu.2]
      · have hdist : dist u 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_pos.le]
          exact hu_lt
        have hhu := hball hu_pos hdist
        rw [Real.dist_eq, sub_zero] at hhu
        linarith [(abs_lt.mp hhu).2, hu.2]
    have hk_top : Tendsto k atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun M ↦ ?_
      let M' : ℝ := max M 0
      refine ⟨h M' + 1, fun y hy ↦ le_csInf (hk_ne y) fun u hu ↦ ?_⟩
      refine (le_max_left M 0).trans ?_
      by_contra hnot
      have hle := hh_mono hu.1 (le_max_right M 0) (lt_of_not_ge hnot).le
      linarith [hu.2]
    obtain ⟨ψ, hψ, hψ_le⟩ := exists_isClassKInf_le hk_mono hk_zero hk_pos hk_top
    let α₂ : ℝ → ℝ := Dynamics.invClassKInf ψ hψ
    have hα₂ : IsClassKInf α₂ := Dynamics.isClassKInf_invClassKInf hψ
    have hh_le_α₂ : ∀ {u : ℝ}, 0 ≤ u → h u ≤ α₂ u := by
      intro u hu
      by_contra hnot
      have hlt : α₂ u < h u := lt_of_not_ge hnot
      have hα₂_nonneg : 0 ≤ α₂ u := Dynamics.invClassKInf_mem_Ici hψ hu
      let y : ℝ := (α₂ u + h u) / 2
      have hy_pos : 0 < y := by dsimp only [y]; linarith
      have hy_lt : y < h u := by dsimp only [y]; linarith
      have hky_le : k y ≤ u := csInf_le (hk_bdd y) ⟨hu, hy_lt.le⟩
      have hψy_le : ψ y ≤ u := (hψ_le y hy_pos.le).trans hky_le
      have hα₂_mono := hα₂.isClassK.monotoneOn (hψ.isClassK.nonneg hy_pos.le) hu hψy_le
      have hα₂_eq : α₂ (ψ y) = y := Dynamics.invClassKInf_apply hψ hy_pos.le
      rw [hα₂_eq] at hα₂_mono
      dsimp only [y] at hα₂_mono
      linarith
    refine ⟨α₁, α₂, hα₁, hα₂, fun x ↦ ⟨?_, ?_⟩⟩
    · exact (hα₁_le ‖x‖ (norm_nonneg x)).trans (csInf_le (hg_bdd ‖x‖) ⟨x, le_rfl, rfl⟩)
    · have hx_mem : x ∈ closedBall (0 : E) ‖x‖ := mem_closedBall_zero_iff.mpr le_rfl
      exact (le_csSup (hh_bdd ‖x‖) ⟨x, hx_mem, rfl⟩).trans (hh_le_α₂ (norm_nonneg x))

end SandwichBounds

/-! ## 2. Khalil Nonlinear Comparison Lemma -/

section KhalilComparison

/-- **Khalil nonlinear comparison principle**: for every class-$\mathcal{K}$ function `α`, there
exists a class-$\mathcal{KL}$ function `β` such that any continuous nonnegative function
`V : ℝ → ℝ` on `[0, ∞)` satisfying `HasDerivWithinAt V d (Set.Ici t) t` with `d ≤ -α (V t)` for
all `0 ≤ t` obeys `V t ≤ β (V 0) t` for all `0 ≤ t`. -/
theorem exists_isClassKL_le_of_hasDerivWithinAt_le_neg_isClassK {α : ℝ → ℝ} (hα : IsClassK α) :
    ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧
      ∀ V : ℝ → ℝ, ContinuousOn V (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → 0 ≤ V t) →
        (∀ t : ℝ, 0 ≤ t → ∃ d : ℝ, HasDerivWithinAt V d (Set.Ici t) t ∧ d ≤ -α (V t)) →
        ∀ t : ℝ, 0 ≤ t → V t ≤ β (V 0) t := by
  let α₁ : ℝ → ℝ := fun s ↦ min (α s) s
  have hα₁ : IsClassK α₁ :=
    ⟨continuous_min.comp_continuousOn (hα.continuousOn.prodMk continuousOn_id),
      by simp [α₁, hα.map_zero],
      fun a ha b hb hab ↦ min_lt_min (hα.strictMonoOn ha hb hab) hab⟩
  have hα₁_pos : ∀ {s : ℝ}, 0 < s → 0 < α₁ s := fun hs ↦ lt_min (hα.pos hs) hs
  have hα₁_le_id : ∀ {s : ℝ}, 0 < s → α₁ s ≤ s := fun _ ↦ min_le_right _ _
  have hα₁_le_α : ∀ s : ℝ, α₁ s ≤ α s := fun _ ↦ min_le_left _ _
  have hinv_contAt : ∀ {s : ℝ}, 0 < s → ContinuousAt (fun u ↦ (α₁ u)⁻¹) s := fun hs ↦
    ((hα₁.continuousOn.mono Ioi_subset_Ici_self).continuousAt
      (isOpen_Ioi.mem_nhds hs)).inv₀ (hα₁_pos hs).ne'
  have hinv_contOn : ContinuousOn (fun s ↦ (α₁ s)⁻¹) (Ioi 0) :=
    fun s hs ↦ (hinv_contAt (mem_Ioi.mp hs)).continuousWithinAt
  let η : ℝ → ℝ := fun r ↦ ∫ s in (1 : ℝ)..r, (α₁ s)⁻¹
  have hη_deriv : ∀ {r : ℝ}, 0 < r → HasDerivAt η (α₁ r)⁻¹ r := by
    intro r hr
    have hint : IntervalIntegrable (fun s ↦ (α₁ s)⁻¹) volume 1 r := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
      have hs_pos : 0 < s := by
        rcases mem_uIcc.mp hs with h | h
        · linarith [h.1]
        · linarith [h.1]
      exact (hinv_contAt hs_pos).continuousWithinAt
    have hsm : StronglyMeasurableAtFilter (fun s ↦ (α₁ s)⁻¹) (𝓝 r) volume :=
      hinv_contOn.stronglyMeasurableAtFilter isOpen_Ioi r hr
    exact intervalIntegral.integral_hasDerivAt_right hint hsm (hinv_contAt hr)
  have hη_cont : ContinuousOn η (Ioi 0) := fun r hr ↦
    (hη_deriv (mem_Ioi.mp hr)).continuousAt.continuousWithinAt
  have hη_strictMono : StrictMonoOn η (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hη_cont fun r hr ↦ ?_
    rw [interior_Ioi] at hr
    rw [(hη_deriv (mem_Ioi.mp hr)).deriv]
    exact inv_pos.mpr (hα₁_pos (mem_Ioi.mp hr))
  have hη_atTop : Tendsto η atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hint_inv : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 1 r := by
      refine ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun s hs ↦ ?_)
      have hs_pos : 0 < s := by
        rcases mem_uIcc.mp hs with h | h
        · linarith [h.1]
        · linarith [h.1]
      exact hs_pos.ne'
    have hint_η : IntervalIntegrable (fun s ↦ (α₁ s)⁻¹) volume 1 r := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
      have hs_pos : 0 < s := by
        rcases mem_uIcc.mp hs with h | h
        · linarith [h.1]
        · linarith [h.1]
      exact (hinv_contAt hs_pos).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hr hint_inv hint_η fun s hs ↦
      inv_anti₀ (hα₁_pos (by linarith [(mem_Icc.mp hs).1]))
        (hα₁_le_id (by linarith [(mem_Icc.mp hs).1]))
    rwa [integral_inv_of_pos zero_lt_one hr_pos, div_one] at hmono
  have hη_atBot : Tendsto η (𝓝[>] 0) atBot := by
    refine tendsto_atBot_mono' (𝓝[>] 0) ?_ Real.tendsto_log_nhdsGT_zero
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    have hr1 : 0 < r := (mem_Ioc.mp hr).1
    have hr2 : r ≤ 1 := (mem_Ioc.mp hr).2
    have hint_inv : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume r 1 := by
      refine ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun s hs ↦ ?_)
      have hs_pos : 0 < s := by
        rcases mem_uIcc.mp hs with h | h
        · linarith [h.1]
        · linarith [h.1]
      exact hs_pos.ne'
    have hint_η : IntervalIntegrable (fun s ↦ (α₁ s)⁻¹) volume r 1 := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
      have hs_pos : 0 < s := by
        rcases mem_uIcc.mp hs with h | h
        · linarith [h.1]
        · linarith [h.1]
      exact (hinv_contAt hs_pos).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hr2 hint_inv hint_η fun s hs ↦
      inv_anti₀ (hα₁_pos (by linarith [hr1, (mem_Icc.mp hs).1]))
        (hα₁_le_id (by linarith [hr1, (mem_Icc.mp hs).1]))
    rw [integral_inv_of_pos hr1 zero_lt_one, one_div, Real.log_inv] at hmono
    have hsymm : η r = -∫ s in r..(1 : ℝ), (α₁ s)⁻¹ := intervalIntegral.integral_symm r 1
    linarith
  have hη_surj : ∀ y : ℝ, ∃ r ∈ Ioi (0 : ℝ), η r = y := by
    intro y
    obtain ⟨a, ha_le, ha_pos⟩ := ((hη_atBot.eventually (eventually_le_atBot y)).and
      self_mem_nhdsWithin).exists
    obtain ⟨b, hb_ge, hab⟩ := ((hη_atTop.eventually (eventually_ge_atTop y)).and
      (eventually_ge_atTop a)).exists
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hab
      (hη_cont.mono fun s hs ↦ (mem_Ioi.mp ha_pos).trans_le (mem_Icc.mp hs).1) ⟨ha_le, hb_ge⟩
    exact ⟨r, (mem_Ioi.mp ha_pos).trans_le (mem_Icc.mp hr_mem).1, hr_eq⟩
  let ηInv : ℝ → ℝ := Function.invFunOn η (Ioi 0)
  have hηInv_pos : ∀ y : ℝ, 0 < ηInv y := fun y ↦ Function.invFunOn_mem (hη_surj y)
  have hη_ηInv : ∀ y : ℝ, η (ηInv y) = y := fun y ↦ Function.invFunOn_eq (hη_surj y)
  have hηInv_η : ∀ {r : ℝ}, 0 < r → ηInv (η r) = r := fun {r} hr ↦
    hη_strictMono.injOn (hηInv_pos _) hr (hη_ηInv _)
  have hηInv_strictMono : StrictMono ηInv := by
    intro y₁ y₂ hy
    by_contra hnot
    have hle : η (ηInv y₂) ≤ η (ηInv y₁) :=
      hη_strictMono.monotoneOn (hηInv_pos y₂) (hηInv_pos y₁) (le_of_not_gt hnot)
    rw [hη_ηInv y₂, hη_ηInv y₁] at hle
    linarith
  have hηInv_cont : Continuous ηInv := by
    rw [continuous_iff_continuousAt]
    intro y₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let r₀ : ℝ := ηInv y₀
    have hr₀ : 0 < r₀ := hηInv_pos y₀
    let δ : ℝ := min (ε / 2) (r₀ / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hr₀)
    have ha_pos : 0 < r₀ - δ := by linarith [min_le_right (ε / 2) (r₀ / 2)]
    have hb_pos : 0 < r₀ + δ := by linarith
    have hlt_a : η (r₀ - δ) < y₀ := by
      simpa [r₀, hη_ηInv y₀] using hη_strictMono ha_pos hr₀ (by linarith)
    have hlt_b : y₀ < η (r₀ + δ) := by
      simpa [r₀, hη_ηInv y₀] using hη_strictMono hr₀ hb_pos (by linarith)
    obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo y₀ ⟨hlt_a, hlt_b⟩
    refine ⟨η₀, hη₀, fun y hy ↦ ?_⟩
    obtain ⟨hy_lo, hy_hi⟩ := mem_Ioo.mp (hball hy)
    rw [← hη_ηInv y] at hy_lo hy_hi
    have hr_lo : r₀ - δ < ηInv y := by
      by_contra hnot
      linarith [hη_strictMono.monotoneOn (hηInv_pos y) ha_pos (le_of_not_gt hnot)]
    have hr_hi : ηInv y < r₀ + δ := by
      by_contra hnot
      linarith [hη_strictMono.monotoneOn hb_pos (hηInv_pos y) (le_of_not_gt hnot)]
    rw [Real.dist_eq, abs_lt]
    change -ε < ηInv y - r₀ ∧ ηInv y - r₀ < ε
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hηInv_deriv : ∀ y : ℝ, HasDerivAt ηInv (α₁ (ηInv y)) y := by
    intro y
    have h1 := HasDerivAt.of_local_left_inverse hηInv_cont.continuousAt
      (hη_deriv (hηInv_pos y)) (inv_ne_zero (hα₁_pos (hηInv_pos y)).ne')
      (Eventually.of_forall hη_ηInv)
    rwa [inv_inv] at h1
  have hηInv_atBot : Tendsto ηInv atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r : ℝ := min (ε / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos hε) zero_lt_one
    filter_upwards [eventually_le_atBot (η r)] with y hy
    rw [← hη_ηInv y] at hy
    have hle_r : ηInv y ≤ r := by
      by_contra hnot
      linarith [hη_strictMono hr_pos (hηInv_pos y) (lt_of_not_ge hnot)]
    rw [Real.dist_eq, sub_zero, abs_of_pos (hηInv_pos y)]
    exact hle_r.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  let β : ℝ → ℝ → ℝ := fun r t ↦ if r ≤ 0 then 0 else ηInv (η r - max t 0)
  have hβ_pos_eq : ∀ {r t : ℝ}, 0 < r → 0 ≤ t → β r t = ηInv (η r - t) := fun hr ht ↦ by
    simp [β, not_le.mpr hr, max_eq_left ht]
  have hβ_classKL : IsClassKL β := by
    refine ⟨fun t ht ↦ ⟨?_, by simp [β], fun r₁ hr₁ r₂ hr₂ hr ↦ ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
    · intro r₀ hr₀
      rcases eq_or_lt_of_le (mem_Ici.mp hr₀) with rfl | hr₀_pos
      · rw [ContinuousWithinAt, show β 0 t = 0 by simp [β]]
        have hsub_atBot : Tendsto (fun r : ℝ ↦ η r - t) (𝓝[>] 0) atBot := by
          rw [tendsto_atBot]
          intro b
          filter_upwards [hη_atBot.eventually (eventually_le_atBot (b + t))] with r hr
          linarith
        have hlim : Tendsto (fun r ↦ β r t) (𝓝[>] 0) (𝓝 0) :=
          (hηInv_atBot.comp hsub_atBot).congr'
            (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ_pos_eq (mem_Ioi.mp hr) ht).symm)
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := hlim ε hε
        refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
        rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
        · simpa [β] using hε
        · exact hball hr_pos hdist
      · have hnbhd : Ioi 0 ∈ 𝓝[Set.Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
        have hη_at : ContinuousAt η r₀ :=
          (hη_cont r₀ hr₀_pos).continuousAt (isOpen_Ioi.mem_nhds hr₀_pos)
        have hcont_pos : ContinuousWithinAt (fun r ↦ ηInv (η r - t)) (Ioi 0) r₀ :=
          (hηInv_cont.continuousAt.comp (hη_at.sub continuousAt_const)).continuousWithinAt
        exact (hcont_pos.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun r hr ↦ hβ_pos_eq (mem_Ioi.mp hr) ht)
          (hβ_pos_eq hr₀_pos ht)).mono_of_mem_nhdsWithin hnbhd
    · dsimp only
      rcases eq_or_lt_of_le (mem_Ici.mp hr₁) with rfl | hr₁_pos
      · rw [show β 0 t = 0 by simp [β], hβ_pos_eq hr ht]
        exact hηInv_pos _
      · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr
        rw [hβ_pos_eq hr₁_pos ht, hβ_pos_eq hr₂_pos ht]
        exact hηInv_strictMono (sub_lt_sub_right (hη_strictMono hr₁_pos hr₂_pos hr) t)
    · rcases eq_or_lt_of_le hr with rfl | hr_pos
      · intro t₁ _ t₂ _ _
        simp [β]
      · intro t₁ ht₁ t₂ ht₂ ht
        dsimp only
        rw [hβ_pos_eq hr_pos (mem_Ici.mp ht₁), hβ_pos_eq hr_pos (mem_Ici.mp ht₂)]
        exact hηInv_strictMono.monotone (by linarith)
    · rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [β]
      · have hsub : Tendsto (fun t : ℝ ↦ η r - t) atTop atBot := by
          rw [tendsto_atBot]
          intro b
          filter_upwards [eventually_ge_atTop (η r - b)] with t ht
          linarith
        exact (hηInv_atBot.comp hsub).congr'
          (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hβ_pos_eq hr_pos ht).symm)
  refine ⟨β, hβ_classKL, fun V hV_cont hV_nonneg hV_deriv t ht ↦ ?_⟩
  have hcomp_eps : ∀ {r ε : ℝ}, V 0 < r → 0 < ε → ε < 1 →
      V t ≤ ηInv (η r - (1 - ε) * t) := by
    intro r ε hr_gt hε_pos hε_lt
    have hr_pos : 0 < r := (hV_nonneg 0 le_rfl).trans_lt hr_gt
    let y : ℝ → ℝ := fun s ↦ ηInv (η r - (1 - ε) * s)
    have hy0 : y 0 = r := by simp [y, hηInv_η hr_pos]
    have hy_pos : ∀ s : ℝ, 0 < y s := fun s ↦ hηInv_pos _
    have hy_deriv : ∀ s : ℝ, HasDerivAt y (-(1 - ε) * α₁ (y s)) s := fun s ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ η r - (1 - ε) * u) (-(1 - ε)) s := by
        simpa using ((hasDerivAt_id s).const_mul (1 - ε)).const_sub (η r)
      exact ((hηInv_deriv _).comp s hlin).congr_deriv (by ring)
    by_contra hnot
    have hlt : y t < V t := lt_of_not_ge hnot
    have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by subst h; linarith [hy0]
    let S : Set ℝ := {s ∈ Icc 0 t | V s ≤ y s}
    have hS_closed : IsClosed S := by
      have hS_eq : S = Icc 0 t ∩ (fun s ↦ V s - y s) ⁻¹' Iic 0 := by
        ext s; simp [S]
      rw [hS_eq]
      exact ((hV_cont.mono Icc_subset_Ici_self).sub
        (fun s _ ↦ (hy_deriv s).continuousAt.continuousWithinAt)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, by linarith [hy0]⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ (mem_Icc.mp hs.1).2⟩
    let tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htstar_0 : 0 ≤ tstar := (mem_Icc.mp htstar_mem.1).1
    have htstar_t : tstar ≤ t := (mem_Icc.mp htstar_mem.1).2
    have htstar_lt : tstar < t :=
      lt_of_le_of_ne htstar_t fun h ↦ by linarith [h ▸ htstar_mem.2]
    have hy_lt_after : ∀ s ∈ Ioc tstar t, y s < V s := fun s hs ↦ by_contra fun hnot_s ↦
      not_lt_of_ge (le_csSup hS_bdd
        ⟨⟨htstar_0.trans (mem_Ioc.mp hs).1.le, (mem_Ioc.mp hs).2⟩, le_of_not_gt hnot_s⟩)
        (mem_Ioc.mp hs).1
    have htstar_eq : V tstar = y tstar := by
      have hne : (𝓝[Ioo tstar t] tstar).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT htstar_lt]; infer_instance
      have hV_tend : Tendsto V (𝓝[Ioo tstar t] tstar) (𝓝 (V tstar)) :=
        (hV_cont tstar htstar_0).mono fun s hs ↦ htstar_0.trans (mem_Ioo.mp hs).1.le
      have hy_tend : Tendsto y (𝓝[Ioo tstar t] tstar) (𝓝 (y tstar)) :=
        (hy_deriv tstar).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hy_le_V : y tstar ≤ V tstar := le_of_tendsto_of_tendsto hy_tend hV_tend
        (eventually_nhdsWithin_of_forall fun s hs ↦
          (hy_lt_after s ⟨(mem_Ioo.mp hs).1, (mem_Ioo.mp hs).2.le⟩).le)
      exact le_antisymm htstar_mem.2 hy_le_V
    obtain ⟨d, hd_has, hd_le⟩ := hV_deriv tstar htstar_0
    have hdiff_set : Ioi tstar \ {tstar} = Ioi tstar := by
      ext s
      simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
      intro hs
      exact hs.ne'
    have hd_slope : Tendsto (slope V tstar) (𝓝[>] tstar) (𝓝 d) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hd_has.mono Ioi_subset_Ici_self)
      rwa [hdiff_set] at h1
    have hy_slope : Tendsto (slope y tstar) (𝓝[>] tstar) (𝓝 (-(1 - ε) * α₁ (y tstar))) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        ((hy_deriv tstar).hasDerivWithinAt (s := Ioi tstar))
      rwa [hdiff_set] at h1
    have hslope_le : ∀ᶠ s in 𝓝[>] tstar, slope y tstar s ≤ slope V tstar s := by
      filter_upwards [Ioo_mem_nhdsGT htstar_lt] with s hs
      have hs1 := (mem_Ioo.mp hs).1
      have hs2 := (mem_Ioo.mp hs).2
      rw [slope_def_field, slope_def_field]
      exact div_le_div_of_nonneg_right
        (by linarith [hy_lt_after s ⟨hs1, hs2.le⟩, htstar_eq]) (sub_pos.mpr hs1).le
    have hderiv_le : -(1 - ε) * α₁ (y tstar) ≤ d :=
      le_of_tendsto_of_tendsto hy_slope hd_slope hslope_le
    have hα₁_le : α₁ (y tstar) ≤ α (V tstar) := by
      rw [htstar_eq]; exact hα₁_le_α (y tstar)
    have hα₁_pos_tstar : 0 < α₁ (y tstar) := hα₁_pos (hy_pos tstar)
    nlinarith
  have h_eps : ∀ r : ℝ, V 0 < r → V t ≤ β r t := by
    intro r hr_gt
    have hr_pos : 0 < r := (hV_nonneg 0 le_rfl).trans_lt hr_gt
    have hcont_eps : ContinuousAt (fun ε : ℝ ↦ ηInv (η r - (1 - ε) * t)) 0 := by
      refine hηInv_cont.continuousAt.comp ?_
      exact (continuous_const.sub
        ((continuous_const.sub continuous_id).mul continuous_const)).continuousAt
    have htend : Tendsto (fun ε : ℝ ↦ ηInv (η r - (1 - ε) * t)) (𝓝[>] 0) (𝓝 (β r t)) := by
      have h0 : ηInv (η r - (1 - (0 : ℝ)) * t) = β r t := by
        rw [hβ_pos_eq hr_pos ht]; ring_nf
      simpa only [h0] using hcont_eps.tendsto.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), V t ≤ ηInv (η r - (1 - ε) * t) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact hcomp_eps hr_gt (mem_Ioo.mp hε).1 (mem_Ioo.mp hε).2
    exact ge_of_tendsto htend hle
  have hr_tend : Tendsto (fun r : ℝ ↦ β r t) (𝓝[>] (V 0)) (𝓝 (β (V 0) t)) :=
    ((hβ_classKL.isClassK_left ht).continuousOn (V 0) (hV_nonneg 0 le_rfl)).tendsto.mono_left
      (nhdsWithin_mono (V 0) fun r hr ↦ (hV_nonneg 0 le_rfl).trans (mem_Ioi.mp hr).le)
  have hle_r : ∀ᶠ r in 𝓝[>] (V 0), V t ≤ β r t :=
    eventually_nhdsWithin_of_forall fun r hr ↦ h_eps r (mem_Ioi.mp hr)
  exact ge_of_tendsto hr_tend hle_r

end KhalilComparison

/-! ## 3. Active Algebraic Decay and Zero-Dissipation Sharpness Witnesses -/

section Witnesses

/-- **Active algebraic decay witness**: for `α r = r ^ 2` (class $\mathcal{K}$) and
`β r t = r / (1 + r * t)` (class $\mathcal{KL}$), the trajectory `V t = (1 + t)⁻¹` is continuous
and nonnegative on `[0, ∞)`, satisfies `HasDerivWithinAt V (-α (V t)) (Set.Ici t) t` and
`V t = β (V 0) t` for all `0 ≤ t`, and converges to `0` as `t → +∞`. -/
theorem exists_rationalDecay_classKL_witness :
    ∃ (α : ℝ → ℝ) (β : ℝ → ℝ → ℝ) (V : ℝ → ℝ),
      IsClassK α ∧ IsClassKL β ∧
      ContinuousOn V (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ V t) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt V (-α (V t)) (Set.Ici t) t) ∧
      (∀ t : ℝ, 0 ≤ t → V t = β (V 0) t) ∧
      Filter.Tendsto V Filter.atTop (𝓝 0) := by
  let α : ℝ → ℝ := fun r ↦ r ^ 2
  let β : ℝ → ℝ → ℝ := fun r t ↦ r / (1 + r * t)
  let V : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  have hβ_KL : IsClassKL β := by
    refine ⟨fun t ht ↦ ⟨?_, by simp [β], fun a ha b hb hab ↦ ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
    · refine continuousOn_id.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun r hr ↦ ?_
      have hpos : 0 < 1 + r * t := by nlinarith [mem_Ici.mp hr]
      exact hpos.ne'
    · have ha_pos : 0 < 1 + a * t := by nlinarith [mem_Ici.mp ha]
      have hb_pos : 0 < 1 + b * t := by nlinarith [mem_Ici.mp hb]
      rw [div_lt_div_iff₀ ha_pos hb_pos]
      nlinarith
    · intro t₁ ht₁ t₂ ht₂ ht
      have h1_pos : 0 < 1 + r * t₁ := by nlinarith [mem_Ici.mp ht₁]
      have hle : 1 + r * t₁ ≤ 1 + r * t₂ := by nlinarith
      exact div_le_div_of_nonneg_left hr h1_pos hle
    · rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp [β]
      · have hden : Tendsto (fun t : ℝ ↦ 1 + r * t) atTop atTop := by
          refine tendsto_atTop_atTop.mpr fun M ↦ ⟨max ((M - 1) / r) 0, fun t ht ↦ ?_⟩
          have h1 : (M - 1) / r ≤ t := (le_max_left ((M - 1) / r) 0).trans ht
          rw [div_le_iff₀ hr_pos] at h1
          linarith
        exact tendsto_const_nhds.div_atTop hden
  refine ⟨α, β, V, isClassK_pow two_ne_zero, hβ_KL,
    (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ ?_,
    fun t ht ↦ inv_nonneg.mpr (by linarith), fun t ht ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · have hpos : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    exact hpos.ne'
  · have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    exact (hlin.inv (by linarith : 1 + t ≠ 0)).hasDerivWithinAt.congr_deriv
      (by simp [α, V]; ring)
  · simp [β, V]
  · exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_atTop.mpr fun M ↦ ⟨M - 1, fun t ht ↦ by linarith⟩)

/-- **Zero-dissipation sharpness witness**: the constant trajectory `V t = 1` is continuous and
strictly positive on `[0, ∞)` and satisfies `HasDerivWithinAt V 0 (Set.Ici t) t` (so `-V'(t) = 0`)
for all `0 ≤ t`, yet `V` does not converge to `0` as `t → +∞`. -/
theorem not_tendsto_zero_of_zero_dissipation :
    ∃ V : ℝ → ℝ, ContinuousOn V (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 < V t) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt V 0 (Set.Ici t) t) ∧
      ¬ Filter.Tendsto V Filter.atTop (𝓝 0) := by
  refine ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ zero_lt_one,
    fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) 1, fun hlim ↦ ?_⟩
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h1

end Witnesses

end ODE

end
