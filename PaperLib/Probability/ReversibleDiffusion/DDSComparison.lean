module

public import PaperLib.Probability.ReversibleDiffusion.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.BrownianMotion.StrongMarkov
import Mathlib.MeasureTheory.Function.Floor

/-!
# Brownian Joint Reflection, Two-Window Lower Bounds, and DDS Running-Maximum Coupling

Standard Lean axioms 1D Brownian reflection identities, two-window barrier-and-occupation lower
bounds, and
Dambis–Dubins–Schwarz running-maximum folded-normal upper couplings for symmetric divergence-form
diffusions `IsLocalDivFormDiffusion π a ℱ P X`:

1. **Filtration negation invariance and Bachelier joint reflection**: negation closure
   `IsFilteredPreBrownianReal.neg`, the joint first-passage and terminal-value reflection identity
   `P {τ^B_b ≤ T ∧ B_T ≤ c} = P {2 b - c ≤ B_T}` (`b > 0`, `c ≤ b`,
   `IsFilteredPreBrownianReal.measure_levelPassageTime_le_inter_le_eq`), and the one-sided infimum
   plus terminal ray identity `P {(∀ u ∈ [0, T], -b < W_u) ∧ a ≤ W_T} = P {W_T ∈ [a, a + 2 b)}`
   (`IsFilteredPreBrownianReal.measure_gt_inf_inter_Ici_eq_Ico`).
2. **Two-window Brownian lower bound**: product Gaussian lower bound for staying strictly above `-1`
   on `[0, T₂]` while remaining above `L ≥ -1` throughout `[T₁, T₂]`
   (`IsFilteredPreBrownianReal.measure_two_window_ge`,
   `ProbabilityTheory.gaussianReal_Ioo_neg_one_one_pos`).
3. **DDS running-maximum folded-normal upper coupling**: probability-space coupling `(X'_t, S_t)`
   matching the marginal law `(P x).map (X t)` with a folded-normal variable `S_t ≥ 0` of variance
   scale `K' t` such that `Φ(X'_t) ≤ Φ(x) + K t + S_t` almost surely
   (`IsLocalDivFormDiffusion.exists_dds_runningMax_domination`).

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.neg`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.measure_levelPassageTime_le_inter_le_eq`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.measure_gt_inf_inter_Ici_eq_Ico`.
* `ProbabilityTheory.gaussianReal_Ioo_neg_one_one_pos`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.measure_two_window_ge`.
* `ProbabilityTheory.IsLocalDivFormDiffusion.exists_dds_runningMax_domination`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section BrownianReflectionAndTwoWindow

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W B : ℝ≥0 → Ω → ℝ}

/-- Negating a filtered pre-Brownian motion preserves `IsFilteredPreBrownianReal` relative to the
same filtration `ℱ`. -/
theorem neg (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal ℱ (-W) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.neg
  adapted t := (hW.adapted t).neg
  indep_sub s t hst := by
    have heq : (-W) t - (-W) s = (fun x : ℝ ↦ -x) ∘ (W t - W s) := by
      ext ω; simp [ sub_eq_add_neg, add_comm]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hW.indep_sub hst)
      (MeasurableSpace.comap_mono measurable_neg.comap_le)

private lemma map_neg_rat_eq_self {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P)
    (hmeas : ∀ u, Measurable (Y u)) :
    let Ψ : Ω → (ℚ → ℝ) := fun ω q ↦ Y (q : ℝ).toNNReal ω
    P.map (-Ψ) = P.map Ψ := by
  intro Ψ
  have := (hY.hasLaw_eval 0).isProbabilityMeasure
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun q ↦ hmeas (q : ℝ).toNNReal
  have hneg_meas : Measurable (fun x : ℚ → ℝ ↦ -x) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q).neg
  have hcomp_neg_Ψ : (-Ψ) = (fun x : ℚ → ℝ ↦ -x) ∘ Ψ := rfl
  rw [hcomp_neg_Ψ, ← Measure.map_map hneg_meas hΨ_meas]
  let Q : ∀ I : Finset ℚ, Measure (∀ i : I, ℝ) := fun I ↦ (P.map Ψ).map I.restrict
  have hQ_fin : ∀ I : Finset ℚ, IsFiniteMeasure (Q I) := fun _ ↦ by dsimp [Q]; infer_instance
  have hlim₁ : IsProjectiveLimit ((P.map Ψ).map (fun x : ℚ → ℝ ↦ -x)) Q := by
    intro I
    dsimp [Q]
    have hrest_meas : Measurable (I.restrict : (ℚ → ℝ) → (I → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    rw [Measure.map_map hrest_meas hneg_meas,
      Measure.map_map (hrest_meas.comp hneg_meas) hΨ_meas,
      Measure.map_map hrest_meas hΨ_meas]
    let idx : ℚ → ℝ≥0 := fun q ↦ (q : ℝ).toNNReal
    let J : Finset ℝ≥0 := I.image idx
    let pull : (J → ℝ) → (I → ℝ) := fun y i ↦ y ⟨idx i.1, Finset.mem_image_of_mem idx i.2⟩
    have hpull_meas : Measurable pull := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have h1 : ((I.restrict ∘ (fun x : ℚ → ℝ ↦ -x)) ∘ Ψ) =
        pull ∘ (fun ω ↦ J.restrict ((-Y) · ω)) := rfl
    have h2 : (I.restrict ∘ Ψ) = pull ∘ (fun ω ↦ J.restrict (Y · ω)) := rfl
    have hJ_meas : Measurable (fun ω ↦ J.restrict (Y · ω)) :=
      measurable_pi_iff.mpr fun j ↦ hmeas j.1
    have hJneg_meas : Measurable (fun ω ↦ J.restrict ((-Y) · ω)) :=
      measurable_pi_iff.mpr fun j ↦ (hmeas j.1).neg
    rw [h1, h2, ← Measure.map_map hpull_meas hJneg_meas,
      ← Measure.map_map hpull_meas hJ_meas, (hY.neg.hasLaw J).map_eq, (hY.hasLaw J).map_eq]
  have hlim₂ : IsProjectiveLimit (P.map Ψ) Q := fun _ ↦ rfl
  exact hlim₁.unique hlim₂

private lemma measurable_eval_nat_indexed {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {idx : α → ℕ} (hidx : Measurable idx)
    {ev : ℕ → β → γ} (hev : ∀ k, Measurable (ev k)) :
    Measurable (fun p : α × β ↦ ev (idx p.1) p.2) := by
  intro s hs
  have heq : (fun p : α × β ↦ ev (idx p.1) p.2) ⁻¹' s =
      ⋃ k : ℕ, (idx ⁻¹' {k}) ×ˢ (ev k ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (hidx (measurableSet_singleton k)).prod (hev k hs)

private lemma tendsto_le_iff_forall_exists {a : ℕ → ℝ} {L r : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    L ≤ r ↔ ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, a m ≤ r + 1 / ((k : ℝ) + 1) := by
  constructor
  · intro hLr k
    have hlt : L < r + 1 / ((k : ℝ) + 1) :=
      lt_of_le_of_lt hLr (lt_add_of_pos_right r (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds hlt))
    exact ⟨N, fun m hm ↦ (hN m hm).le⟩
  · intro h
    have hle_k : ∀ k : ℕ, L ≤ r + 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨N, hN⟩ := h k
      exact le_of_tendsto ha (eventually_atTop.mpr ⟨N, hN⟩)
    have htend : Tendsto (fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto htend (Eventually.of_forall hle_k)

private lemma tendsto_dyadicFloor_toNNReal (s : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (((⌊(s : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) / (2 : ℚ) ^ m : ℚ) : ℝ).toNNReal)
      atTop (𝓝 s) := by
  have hreal : Tendsto (fun m : ℕ ↦ (((⌊(s : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) / (2 : ℚ) ^ m : ℚ) : ℝ))
      atTop (𝓝 (s : ℝ)) := by
    have hcast : ∀ m : ℕ, (((⌊(s : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) / (2 : ℚ) ^ m : ℚ) : ℝ) =
        (⌊(s : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m := fun m ↦ by push_cast; rfl
    simp_rw [hcast]
    have hlo : ∀ m : ℕ, (s : ℝ) - (1 / 2 : ℝ) ^ m ≤
        (⌊(s : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m := fun m ↦ by
      rw [le_div_iff₀ (by positivity)]
      have h1 : ((s : ℝ) - (1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m = (s : ℝ) * (2 : ℝ) ^ m - 1 := by
        rw [one_div_pow]; field_simp
      rw [h1]
      linarith [Nat.lt_floor_add_one ((s : ℝ) * (2 : ℝ) ^ m)]
    have hhi : ∀ m : ℕ, (⌊(s : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m ≤ (s : ℝ) := fun m ↦
      (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
    have hlim_lo : Tendsto (fun m : ℕ ↦ (s : ℝ) - (1 / 2 : ℝ) ^ m) atTop (𝓝 (s : ℝ)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds hlo hhi
  have hnn : Tendsto
      (fun m : ℕ ↦ (((⌊(s : ℝ) * (2 : ℝ) ^ m⌋₊ : ℚ) / (2 : ℚ) ^ m : ℚ) : ℝ).toNNReal)
      atTop (𝓝 ((s : ℝ).toNNReal)) :=
    (continuous_real_toNNReal.tendsto (s : ℝ)).comp hreal
  rwa [Real.toNNReal_coe] at hnn

/-- **Bachelier's joint first-passage and terminal-value reflection identity**: for a filtered
pre-Brownian motion `B` with continuous paths starting at `0`, `0 < b`, `c ≤ b`, and `T : ℝ≥0`,
`P {ω | levelPassageTime B b ω ≤ T ∧ B T ω ≤ c} = P {ω | 2 * b - c ≤ B T ω}`. -/
theorem measure_levelPassageTime_le_inter_le_eq (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    {b c : ℝ} (hb : 0 < b) (hcb : c ≤ b) (T : ℝ≥0) :
    P {ω | levelPassageTime B b ω ≤ T ∧ B T ω ≤ c} = P {ω | 2 * b - c ≤ B T ω} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let τ : Ω → WithTop ℝ≥0 := levelPassageTime B b
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelPassageTime hB.adapted hcont b
  have hτ_meas : Measurable τ := hτ.measurable'
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    have hlt : ∀ᵐ ω ∂P, τ ω < ⊤ :=
      (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
        simpa [τ, driftedBrownian_zero_one] using
          hB.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0) hb
    exact hlt.mono fun _ h ↦ h.ne
  let Bsh : ℝ≥0 → Ω → ℝ := shiftedBrownian B τ
  have hBsh_pre : IsPreBrownianReal Bsh P :=
    hB.isPreBrownianReal_shiftedBrownian (Eventually.of_forall hcont) hτ hτ_fin
  have hBsh_meas : ∀ t, Measurable (Bsh t) := fun t ↦
    measurable_shiftedBrownian (fun s ↦ (hB.adapted s).mono (ℱ.le s) le_rfl) hcont hτ t
  have hBsh_cont : ∀ ω, Continuous (Bsh · ω) := fun ω ↦
    ((hcont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hind_sh := hB.indep_shiftedBrownian_stoppedMeasurableSpace hcont hτ hτ_fin
  let Ψ : Ω → (ℚ → ℝ) := fun ω q ↦ Bsh (q : ℝ).toNNReal ω
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun q ↦ hBsh_meas (q : ℝ).toNNReal
  have hneg_meas : Measurable (fun x : ℚ → ℝ ↦ -x) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q).neg
  have hΨ_comap : MeasurableSpace.comap Ψ inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ Bsh t ω) inferInstance := by
    have hcomp : Ψ = (fun (f : ℝ≥0 → ℝ) (q : ℚ) ↦ f (q : ℝ).toNNReal) ∘ (fun ω t ↦ Bsh t ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun q : ℚ ↦ measurable_pi_apply (q : ℝ).toNNReal).comap_le
  have hnegΨ_comap : MeasurableSpace.comap (-Ψ) inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ Bsh t ω) inferInstance := by
    have hcomp : (-Ψ) = (fun x : ℚ → ℝ ↦ -x) ∘ Ψ := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hneg_meas.comap_le).trans hΨ_comap
  have hind_pos : IndepFun τ Ψ P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le hind_sh.symm hτ.measurable.comap_le hΨ_comap)
  have hind_neg : IndepFun τ (-Ψ) P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le hind_sh.symm hτ.measurable.comap_le hnegΨ_comap)
  have hnegΨ_meas : Measurable (-Ψ) := hneg_meas.comp hΨ_meas
  have hmap_pair : P.map (fun ω ↦ (τ ω, Ψ ω)) = P.map (fun ω ↦ (τ ω, (-Ψ) ω)) := by
    rw [hind_pos.map_prod_eq_prod_map_map hτ_meas.aemeasurable hΨ_meas.aemeasurable,
      hind_neg.map_prod_eq_prod_map_map hτ_meas.aemeasurable hnegΨ_meas.aemeasurable,
      map_neg_rat_eq_self hBsh_pre hBsh_meas]
  let floorIdx : ℕ → WithTop ℝ≥0 → ℕ :=
    fun m u ↦ ⌊((T - u.untopD 0 : ℝ≥0) : ℝ) * (2 : ℝ) ^ m⌋₊
  have hfloor_meas : ∀ m, Measurable (floorIdx m) := fun m ↦ by
    have h1 : Measurable (fun u : WithTop ℝ≥0 ↦ ((T - u.untopD 0 : ℝ≥0) : ℝ) * (2 : ℝ) ^ m) :=
      ((NNReal.continuous_coe.comp (continuous_const.sub continuous_id)).measurable.comp
        (measurable_id.untopD 0)).mul_const _
    exact h1.nat_floor
  let evalDyad : ℕ → WithTop ℝ≥0 → (ℚ → ℝ) → ℝ :=
    fun m u x ↦ x ((floorIdx m u : ℚ) / (2 : ℚ) ^ m)
  have heval_meas : ∀ m, Measurable (fun p : WithTop ℝ≥0 × (ℚ → ℝ) ↦ evalDyad m p.1 p.2) :=
    fun m ↦ measurable_eval_nat_indexed (ev := fun k (x : ℚ → ℝ) ↦ x ((k : ℚ) / (2 : ℚ) ^ m))
      (hfloor_meas m) (fun k ↦ measurable_pi_apply ((k : ℚ) / (2 : ℚ) ^ m))
  let M : Set (WithTop ℝ≥0 × (ℚ → ℝ)) :=
    {p | p.1 ≤ (T : WithTop ℝ≥0)} ∩
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (m : ℕ) (_ : N ≤ m),
        {p | evalDyad m p.1 p.2 ≤ c - b + 1 / ((k : ℝ) + 1)}
  have hM_meas : MeasurableSet M := by
    refine (measurableSet_le measurable_fst measurable_const).inter ?_
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (heval_meas m) measurable_const
  have hpre_pos : (fun ω ↦ (τ ω, Ψ ω)) ⁻¹' M = {ω | τ ω ≤ T ∧ B T ω ≤ c} := by
    ext ω
    simp only [M, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine and_congr_right fun hτT ↦ ?_
    have hfin : τ ω < ⊤ := lt_of_le_of_lt hτT (WithTop.coe_lt_top T)
    have hhit : B ((τ ω).untopD 0) ω = b :=
      (levelPassageTime_spec_of_lt_top (hcont ω) (by rw [h0 ω]; exact hb.le) hfin).1
    have huntop_le : (τ ω).untopD 0 ≤ T := by
      cases hval : τ ω with
      | top => exact False.elim (hfin.ne hval)
      | coe u => exact WithTop.coe_le_coe.mp (hval ▸ hτT)
    have hBsh_val : Bsh (T - (τ ω).untopD 0) ω = B T ω - b := by
      simp only [Bsh, shiftedBrownian_apply, tsub_add_cancel_of_le huntop_le, hhit]
    have htend : Tendsto (fun m ↦ evalDyad m (τ ω) (Ψ ω)) atTop
        (𝓝 (Bsh (T - (τ ω).untopD 0) ω)) :=
      ((hBsh_cont ω).tendsto _).comp (tendsto_dyadicFloor_toNNReal (T - (τ ω).untopD 0))
    rw [← tendsto_le_iff_forall_exists htend, hBsh_val]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hpre_neg : (fun ω ↦ (τ ω, (-Ψ) ω)) ⁻¹' M = {ω | 2 * b - c ≤ B T ω} := by
    ext ω
    simp only [M, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
    have hge_imp : 2 * b - c ≤ B T ω → τ ω ≤ T := fun hBT ↦ by
      rw [show τ = levelPassageTime B b from rfl,
        levelPassageTime_le_iff_le_processRunningMax (hcont ω) T b]
      exact (by linarith : b ≤ B T ω).trans
        (le_processRunningMax_of_mem_Icc (hcont ω) ⟨bot_le, le_rfl⟩)
    constructor
    · rintro ⟨hτT, hlim⟩
      have hfin : τ ω < ⊤ := lt_of_le_of_lt hτT (WithTop.coe_lt_top T)
      have hhit : B ((τ ω).untopD 0) ω = b :=
        (levelPassageTime_spec_of_lt_top (hcont ω) (by rw [h0 ω]; exact hb.le) hfin).1
      have huntop_le : (τ ω).untopD 0 ≤ T := by
        cases hval : τ ω with
        | top => exact False.elim (hfin.ne hval)
        | coe u => exact WithTop.coe_le_coe.mp (hval ▸ hτT)
      have hBsh_val : Bsh (T - (τ ω).untopD 0) ω = B T ω - b := by
        simp only [Bsh, shiftedBrownian_apply, tsub_add_cancel_of_le huntop_le, hhit]
      have htend : Tendsto (fun m ↦ evalDyad m (τ ω) ((-Ψ) ω)) atTop
          (𝓝 (-Bsh (T - (τ ω).untopD 0) ω)) :=
        (((hBsh_cont ω).tendsto _).comp (tendsto_dyadicFloor_toNNReal (T - (τ ω).untopD 0))).neg
      have hle := (tendsto_le_iff_forall_exists htend).mpr hlim
      rw [hBsh_val] at hle
      linarith
    · intro hBT
      have hτT := hge_imp hBT
      refine ⟨hτT, ?_⟩
      have hfin : τ ω < ⊤ := lt_of_le_of_lt hτT (WithTop.coe_lt_top T)
      have hhit : B ((τ ω).untopD 0) ω = b :=
        (levelPassageTime_spec_of_lt_top (hcont ω) (by rw [h0 ω]; exact hb.le) hfin).1
      have huntop_le : (τ ω).untopD 0 ≤ T := by
        cases hval : τ ω with
        | top => exact False.elim (hfin.ne hval)
        | coe u => exact WithTop.coe_le_coe.mp (hval ▸ hτT)
      have hBsh_val : Bsh (T - (τ ω).untopD 0) ω = B T ω - b := by
        simp only [Bsh, shiftedBrownian_apply, tsub_add_cancel_of_le huntop_le, hhit]
      have htend : Tendsto (fun m ↦ evalDyad m (τ ω) ((-Ψ) ω)) atTop
          (𝓝 (-Bsh (T - (τ ω).untopD 0) ω)) :=
        (((hBsh_cont ω).tendsto _).comp (tendsto_dyadicFloor_toNNReal (T - (τ ω).untopD 0))).neg
      exact (tendsto_le_iff_forall_exists htend).mp (by rw [hBsh_val]; linarith)
  have hmeas_pos : Measurable (fun ω ↦ (τ ω, Ψ ω)) := hτ_meas.prodMk hΨ_meas
  have hmeas_neg : Measurable (fun ω ↦ (τ ω, (-Ψ) ω)) := hτ_meas.prodMk (hneg_meas.comp hΨ_meas)
  calc P {ω | τ ω ≤ T ∧ B T ω ≤ c}
      = (P.map (fun ω ↦ (τ ω, Ψ ω))) M := by
          rw [Measure.map_apply hmeas_pos hM_meas, hpre_pos]
    _ = (P.map (fun ω ↦ (τ ω, (-Ψ) ω))) M := by rw [hmap_pair]
    _ = P {ω | 2 * b - c ≤ B T ω} := by
          rw [Measure.map_apply hmeas_neg hM_meas, hpre_neg]

private lemma forall_gt_neg_iff_not_levelPassageTime_le {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (b : ℝ) :
    (∀ u ∈ Set.Icc (0 : ℝ≥0) T, -b < X u ω) ↔ ¬ levelPassageTime (-X) b ω ≤ T := by
  have hneg_cont : Continuous ((-X) · ω) := hcont.neg
  rw [levelPassageTime_le_iff_le_processRunningMax hneg_cont T b, not_le]
  constructor
  · intro h
    obtain ⟨u, hu, heq⟩ := exists_mem_Icc_eq_processRunningMax hneg_cont T
    rw [← heq]
    have hu_gt := h u hu
    dsimp only [Pi.neg_apply]
    linarith
  · intro h u hu
    have hle := le_processRunningMax_of_mem_Icc hneg_cont hu
    dsimp only [Pi.neg_apply] at hle
    linarith

/-- **One-sided Brownian infimum and terminal ray identity**: for a filtered pre-Brownian motion
`W` with continuous paths starting at `0`, `0 < b`, `0 ≤ a`, and `T : ℝ≥0`,
`P {ω | (∀ u ∈ Icc 0 T, -b < W u ω) ∧ a ≤ W T ω} = P {ω | W T ω ∈ Ico a (a + 2 * b)}`. -/
theorem measure_gt_inf_inter_Ici_eq_Ico (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (T : ℝ≥0) :
    P {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T, -b < W u ω) ∧ a ≤ W T ω} =
      P {ω | W T ω ∈ Set.Ico a (a + 2 * b)} := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hnegW : IsFilteredPreBrownianReal ℱ (-W) P := hW.neg
  have hWT_meas : Measurable (W T) := (hW.adapted T).mono (ℱ.le T) le_rfl
  let E : Set Ω := {ω | a ≤ W T ω}
  let H : Set Ω := {ω | levelPassageTime (-W) b ω ≤ T}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hWT_meas
  have hH_meas : MeasurableSet H := measurableSet_le
    (isStoppingTime_levelPassageTime hnegW.adapted (fun ω ↦ (hcont ω).neg) b).measurable'
    measurable_const
  have hset_lhs : {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T, -b < W u ω) ∧ a ≤ W T ω} = E \ (H ∩ E) := by
    ext ω
    simp only [E, H, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff,
      forall_gt_neg_iff_not_levelPassageTime_le (hcont ω) T b]
    tauto
  have hset_HE : H ∩ E = {ω | levelPassageTime (-W) b ω ≤ T ∧ (-W) T ω ≤ -a} := by
    ext ω
    simp only [H, E, mem_inter_iff, mem_ofPred_eq, Pi.neg_apply]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hrefl : P (H ∩ E) = (gaussianReal 0 T) (Set.Ici (a + 2 * b)) := by
    rw [hset_HE, hnegW.measure_levelPassageTime_le_inter_le_eq
      (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) hb (by linarith : -a ≤ b) T]
    have hrew : {ω | 2 * b - -a ≤ (-W) T ω} = {ω | a + 2 * b ≤ (-W) T ω} := by
      ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hrew]
    exact (hnegW.hasLaw_eval T).measure_eq measurableSet_Ici
  have hPE : P E = (gaussianReal 0 T) (Set.Ici a) :=
    (hW.hasLaw_eval T).measure_eq measurableSet_Ici
  have hIco : Set.Ici a \ Set.Ici (a + 2 * b) = Set.Ico a (a + 2 * b) := by
    ext z; simp only [Set.mem_sdiff, mem_Ici, not_le, mem_Ico]
  calc P {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T, -b < W u ω) ∧ a ≤ W T ω}
      = P (E \ (H ∩ E)) := by rw [hset_lhs]
    _ = P E - P (H ∩ E) := measure_sdiff inter_subset_right
          (hH_meas.inter hE_meas).nullMeasurableSet (measure_ne_top P _)
    _ = (gaussianReal 0 T) (Set.Ici a) - (gaussianReal 0 T) (Set.Ici (a + 2 * b)) := by
          rw [hPE, hrefl]
    _ = (gaussianReal 0 T) (Set.Ici a \ Set.Ici (a + 2 * b)) :=
          (measure_sdiff (Ici_subset_Ici.mpr (by linarith)) measurableSet_Ici.nullMeasurableSet
            (measure_ne_top _ _)).symm
    _ = (gaussianReal 0 T) (Set.Ico a (a + 2 * b)) := by rw [hIco]
    _ = P {ω | W T ω ∈ Set.Ico a (a + 2 * b)} :=
          ((hW.hasLaw_eval T).measure_eq measurableSet_Ico).symm

private lemma processRunningMax_le_iff_rat {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (r : ℝ) :
    processRunningMax X T ω ≤ r ↔
      X T ω ≤ r ∧ ∀ q : ℚ, (q : ℝ).toNNReal ≤ T → X (q : ℝ).toNNReal ω ≤ r := by
  rw [processRunningMax_le_iff hcont T r]
  refine ⟨fun h ↦ ⟨h T ⟨bot_le, le_rfl⟩, fun q hqT ↦ h (q : ℝ).toNNReal ⟨bot_le, hqT⟩⟩, ?_⟩
  rintro ⟨hT_le, hq⟩ u ⟨_, huT⟩
  rcases huT.eq_or_lt with rfl | hu_lt
  · exact hT_le
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ u) with hu0 | hu_pos
  · simpa [← hu0] using hq 0 (by simp)
  by_contra hgt
  push Not at hgt
  have hopen : IsOpen (Set.Ioo (0 : ℝ≥0) T ∩ {v : ℝ≥0 | r < X v ω}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hcont)
  have hu_mem : u ∈ Set.Ioo (0 : ℝ≥0) T ∩ {v : ℝ≥0 | r < X v ω} := ⟨⟨hu_pos, hu_lt⟩, hgt⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen u hu_mem
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right (u : ℝ) hε_pos)
  have hq_nn : 0 ≤ (q : ℝ) := u.coe_nonneg.trans hq_lo.le
  have hdist : dist (q : ℝ).toNNReal u < ε := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_pos (sub_pos.mpr hq_lo)]
    linarith
  have hq_in := hball (Metric.mem_ball.mpr hdist)
  exact not_lt_of_ge (hq q hq_in.1.2.le) hq_in.2

/-- **Two-window Brownian barrier and occupation lower bound**: for a filtered pre-Brownian motion
`W` with continuous paths starting at `0`, `0 < T₁ < T₂`, and `-1 ≤ L`,
`(gaussianReal 0 T₁) (Ico (L + 1) (L + 3)) * (gaussianReal 0 (T₂ - T₁)) (Ioo (-1) 1) ≤
P {ω | (∀ u ∈ Icc 0 T₂, -1 < W u ω) ∧ (∀ u ∈ Icc T₁ T₂, L ≤ W u ω)}`. -/
theorem measure_two_window_ge (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T₁ T₂ : ℝ≥0} (hT₁ : 0 < T₁) (hT : T₁ < T₂) {L : ℝ} (hL : -1 ≤ L) :
    ((gaussianReal 0 T₁) (Set.Ico (L + 1) (L + 3))) *
      ((gaussianReal 0 (T₂ - T₁)) (Set.Ioo (-1 : ℝ) 1)) ≤
    P {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T₂, -1 < W u ω) ∧
      (∀ u ∈ Set.Icc T₁ T₂, L ≤ W u ω)} := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hnoatom₁ := nullSingletonClass_gaussianReal (μ := 0) hT₁.ne'
  have hΔ_pos : 0 < T₂ - T₁ := tsub_pos_of_lt hT
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  let E₁ : Set Ω := {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T₁, -1 < W u ω) ∧ L + 1 < W T₁ ω}
  have hE₁_filt : MeasurableSet[ℱ T₁] E₁ := by
    have hτ₁ : IsStoppingTime ℱ (levelPassageTime (-W) 1) :=
      isStoppingTime_levelPassageTime hW.neg.adapted (fun ω ↦ (hcont ω).neg) 1
    have heq : E₁ = {ω | levelPassageTime (-W) 1 ω ≤ T₁}ᶜ ∩ (W T₁ ⁻¹' Set.Ioi (L + 1)) := by
      ext ω
      simp only [E₁, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, mem_Ioi,
        forall_gt_neg_iff_not_levelPassageTime_le (hcont ω) T₁ 1]
    rw [heq]
    exact (hτ₁ T₁).compl.inter (hW.adapted T₁ measurableSet_Ioi)
  have hPE₁ : P E₁ = (gaussianReal 0 T₁) (Set.Ico (L + 1) (L + 3)) := by
    let E₁_cl : Set Ω := {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T₁, -1 < W u ω) ∧ L + 1 ≤ W T₁ ω}
    have hcl_eq : P E₁_cl = (gaussianReal 0 T₁) (Set.Ico (L + 1) (L + 3)) := by
      rw [hW.measure_gt_inf_inter_Ici_eq_Ico hcont h0 zero_lt_one (by linarith) T₁,
        show L + 1 + 2 * 1 = L + 3 by ring]
      exact (hW.hasLaw_eval T₁).measure_eq measurableSet_Ico
    have hsing : P {ω | W T₁ ω = L + 1} = 0 := by
      rw [(hW.hasLaw_eval T₁).measure_eq (measurableSet_singleton _),
        show ({x : ℝ | x = L + 1} : Set ℝ) = {L + 1} from rfl, measure_singleton]
    have hle1 : P E₁ ≤ P E₁_cl := measure_mono fun _ hω ↦ ⟨hω.1, hω.2.le⟩
    have hle2 : P E₁_cl ≤ P E₁ := by
      have hsub : E₁_cl ⊆ E₁ ∪ {ω | W T₁ ω = L + 1} := fun ω hω ↦ by
        rcases eq_or_lt_of_le hω.2 with heq | hlt
        · exact Or.inr heq.symm
        · exact Or.inl ⟨hω.1, hlt⟩
      calc P E₁_cl
          ≤ P (E₁ ∪ {ω | W T₁ ω = L + 1}) := measure_mono hsub
        _ ≤ P E₁ + P {ω | W T₁ ω = L + 1} := measure_union_le _ _
        _ = P E₁ := by rw [hsing, add_zero]
    exact le_antisymm (hle1.trans_eq hcl_eq) (hcl_eq ▸ hle2)
  let Δ : ℝ≥0 := T₂ - T₁
  let sh : Ω → ℝ≥0 → ℝ := fun ω v ↦ W (T₁ + v) ω - W T₁ ω
  let Y : ℝ≥0 → Ω → ℝ := fun v ω ↦ -(sh ω v)
  have hY_cont : ∀ ω, Continuous (Y · ω) := fun ω ↦
    (((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const).neg
  have hY_meas : ∀ v, StronglyMeasurable (Y v) := fun v ↦
    (((hW_meas (T₁ + v)).sub (hW_meas T₁)).neg).stronglyMeasurable
  let E₂ : Set Ω := {ω | processRunningMax Y Δ ω < 1}
  have hE₂_comap : MeasurableSet[MeasurableSpace.comap sh inferInstance] E₂ := by
    have hlt_iff : ∀ x : ℝ, x < 1 ↔ ∃ k : ℕ, x ≤ 1 - 1 / ((k : ℝ) + 1) := fun x ↦ by
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - x))
        have hpos : 0 < 1 - x := sub_pos.mpr hx
        have hk1 : 1 / ((k : ℝ) + 1) < 1 - x :=
          (div_lt_iff₀ (by positivity)).mpr
            (((div_lt_iff₀ hpos).mp (hk.trans (lt_add_one _))).trans_eq (mul_comm _ _))
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        exact lt_of_le_of_lt hk (sub_lt_self 1 (by positivity))
    have heq : E₂ = ⋃ k : ℕ,
        ({ω | -(sh ω Δ) ≤ 1 - 1 / ((k : ℝ) + 1)} ∩
          ⋂ (q : ℚ) (_ : (q : ℝ).toNNReal ≤ Δ),
            {ω | -(sh ω (q : ℝ).toNNReal) ≤ 1 - 1 / ((k : ℝ) + 1)}) := by
      ext ω
      simp only [E₂, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      rw [hlt_iff]
      exact exists_congr fun k ↦ processRunningMax_le_iff_rat (hY_cont ω) Δ _
    rw [heq]
    have hcoord : ∀ v : ℝ≥0, Measurable[MeasurableSpace.comap sh inferInstance]
        (fun ω ↦ -(sh ω v)) := fun v ↦
      ((measurable_pi_apply v).comp (comap_measurable sh)).neg
    refine MeasurableSet.iUnion fun k ↦ (measurableSet_le (hcoord Δ) measurable_const).inter ?_
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (hcoord _) measurable_const
  have hPE₂ : P E₂ = (gaussianReal 0 Δ) (Set.Ioo (-1 : ℝ) 1) := by
    have hY_pre : IsPreBrownianReal Y P := (hW.toIsPreBrownianReal.shift T₁).neg
    have hY_filt := hY_pre.isFilteredPreBrownianReal_natural hY_meas
    have hE₂_meas : MeasurableSet E₂ :=
      measurableSet_lt (measurable_processRunningMax (fun v ↦ (hY_meas v).measurable) hY_cont Δ)
        measurable_const
    have hcompl_eq : E₂ᶜ = {ω | 1 ≤ processRunningMax Y Δ ω} := by ext ω; simp [E₂]
    have hP_compl : P E₂ᶜ = (gaussianReal 0 Δ) {z : ℝ | 1 ≤ |z|} := by
      rw [hcompl_eq, hY_filt.measure_le_processRunningMax_eq_abs hY_cont (fun ω ↦ by simp [Y, sh])
        hΔ_pos zero_le_one]
      exact (hY_pre.hasLaw_eval Δ).measure_eq
        (measurableSet_le measurable_const continuous_abs.measurable)
    have hIoo_compl : ({z : ℝ | 1 ≤ |z|} : Set ℝ)ᶜ = Set.Ioo (-1 : ℝ) 1 := by
      ext z; simp only [mem_compl_iff, mem_ofPred_eq, not_le, abs_lt, mem_Ioo]
    have h1 := prob_add_prob_compl (μ := P) hE₂_meas
    have h2 := prob_add_prob_compl (μ := gaussianReal 0 Δ) (s := {z : ℝ | 1 ≤ |z|})
      (measurableSet_le measurable_const continuous_abs.measurable)
    rw [hP_compl] at h1
    rw [hIoo_compl, add_comm ((gaussianReal 0 Δ) _)] at h2
    exact ENNReal.add_left_inj (measure_ne_top _ _) |>.mp (h1.trans h2.symm)
  have hind := (Indep_iff _ _ _).mp (hW.indep_comap_shifted_filtration hcont T₁) E₂ E₁
    hE₂_comap hE₁_filt
  have hsub : E₂ ∩ E₁ ⊆ {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T₂, -1 < W u ω) ∧
      (∀ u ∈ Set.Icc T₁ T₂, L ≤ W u ω)} := by
    rintro ω ⟨hω₂, hω₁_inf, hω₁_end⟩
    have hwin₂ : ∀ u ∈ Set.Icc T₁ T₂, L < W u ω := fun u hu ↦ by
      have hv_mem : u - T₁ ∈ Set.Icc 0 Δ := ⟨bot_le, tsub_le_tsub_right hu.2 T₁⟩
      have hY_le : Y (u - T₁) ω < 1 :=
        (le_processRunningMax_of_mem_Icc (hY_cont ω) hv_mem).trans_lt hω₂
      have huv : T₁ + (u - T₁) = u := add_tsub_cancel_of_le hu.1
      dsimp only [Y, sh] at hY_le
      rw [huv] at hY_le
      linarith
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ (hwin₂ u hu).le⟩
    by_cases hu₁ : u ≤ T₁
    · exact hω₁_inf u ⟨hu.1, hu₁⟩
    · exact lt_of_le_of_lt hL (hwin₂ u ⟨(not_le.mp hu₁).le, hu.2⟩)
  calc ((gaussianReal 0 T₁) (Set.Ico (L + 1) (L + 3))) *
          ((gaussianReal 0 Δ) (Set.Ioo (-1 : ℝ) 1))
      = P E₂ * P E₁ := by rw [hPE₁, hPE₂, mul_comm]
    _ = P (E₂ ∩ E₁) := hind.symm
    _ ≤ P {ω | (∀ u ∈ Set.Icc (0 : ℝ≥0) T₂, -1 < W u ω) ∧
          (∀ u ∈ Set.Icc T₁ T₂, L ≤ W u ω)} := measure_mono hsub

end BrownianReflectionAndTwoWindow

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

/-- For any nonzero variance `v ≠ 0`, `gaussianReal 0 v` assigns strictly positive mass to
`(-1, 1)`. -/
theorem gaussianReal_Ioo_neg_one_one_pos {v : ℝ≥0} (hv : v ≠ 0) :
    0 < (gaussianReal 0 v) (Set.Ioo (-1 : ℝ) 1) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hvol : volume (Set.Ioo (-1 : ℝ) 1) = 0 :=
    gaussianReal_absolutelyContinuous' 0 hv hzero
  rw [Real.volume_Ioo] at hvol
  norm_num at hvol

section DDSRunningMaxCoupling

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {π a : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma intervalIntegral_le_mul_of_forall_le {f : ℝ → ℝ} {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hf : ∀ u, f u ≤ C) :
    ∫ u in (0 : ℝ)..t, f u ≤ C * t := by
  rw [intervalIntegral.integral_of_le ht]
  by_cases hint : Integrable f (volume.restrict (Set.Ioc 0 t))
  · calc ∫ u in Set.Ioc 0 t, f u
        ≤ ∫ _ in Set.Ioc 0 t, C := integral_mono hint (integrable_const C) hf
      _ = C * t := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht, smul_eq_mul, mul_comm]
  · rw [integral_undef hint]
    exact mul_nonneg hC ht

/-- **Dambis–Dubins–Schwarz running-maximum folded-normal upper coupling**: if $(P, X)$ is a
non-explosive `IsLocalDivFormDiffusion` and $\Phi \in C^2(\mathbb{R}^d)$ satisfies
$\mathcal{L}_{\pi, a} \Phi \le K$ ($K \ge 0$) and $2 a \|\nabla \Phi\|^2 \le K'$ ($K' > 0$)
everywhere, then for every $x \in \mathbb{R}^d$ and $t > 0$ there exists a probability space
$(\Omega', \mathcal{F}', P')$ carrying $X'_t \sim X_t$ under $P_x$ and a nonnegative random
variable $S_t \ge 0$ with folded-normal tail $P'(S_t \ge u) = \mathcal{N}(0, K' t)(\{|z| \ge u\})$
($u \ge 0$) such that $\Phi(X'_t) \le \Phi(x) + K t + S_t$ $P'$-almost surely. -/
theorem IsLocalDivFormDiffusion.exists_dds_runningMax_domination
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X))
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 < K')
    (hgen : ∀ y, divFormGenerator π a Φ y ≤ K)
    (hqv : ∀ y, 2 * a y * ‖eucGrad Φ y‖ ^ 2 ≤ K')
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ')
      (X't : Ω' → EuclideanSpace ℝ (Fin d)) (St : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ Measurable X't ∧ P'.map X't = (P x).map (X t) ∧
      Measurable St ∧ (∀ ω', 0 ≤ St ω') ∧
      (∀ u : ℝ, 0 ≤ u →
        P' {ω' | u ≤ St ω'} = (gaussianReal 0 (K' * t).toNNReal) {z : ℝ | u ≤ |z|}) ∧
      (∀ᵐ ω' ∂P', Φ (X't ω') ≤ Φ x + K * t + St ω') := by
  have hPx : IsProbabilityMeasure (P x) := h.isProb x
  obtain ⟨𝒢, W, hW, hW_cont, hW_0, hDDS⟩ := (h.nonExplosive_properties hnonexp).2.2.2 Φ x hΦ
  let T_qv : ℝ≥0 := (K' * t).toNNReal
  have hT_qv_pos : 0 < T_qv := Real.toNNReal_pos.mpr (mul_pos hK' ht)
  let S : Ω → ℝ := processRunningMax W T_qv
  have hS_meas : Measurable S :=
    measurable_processRunningMax (fun s ↦ (hW.adapted s).mono (𝒢.le s) le_rfl) hW_cont T_qv
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦
    hW_0 ω ▸ le_processRunningMax_of_mem_Icc (hW_cont ω) ⟨le_rfl, bot_le⟩
  have hS_tail : ∀ u : ℝ, 0 ≤ u →
      (P x) {ω | u ≤ S ω} = (gaussianReal 0 T_qv) {z : ℝ | u ≤ |z|} := fun u hu ↦ by
    rw [hW.measure_le_processRunningMax_eq_abs hW_cont hW_0 hT_qv_pos hu]
    exact (hW.hasLaw_eval T_qv).measure_eq
      (measurableSet_le measurable_const continuous_abs.measurable)
  have hdom_ae : ∀ᵐ ω ∂P x, Φ (X t ω) ≤ Φ x + K * t + S ω := by
    filter_upwards [hDDS] with ω hω
    have hrep := hω.2.2 t ht.le
    have hdr_le : ∫ u in (0 : ℝ)..t, divFormGenerator π a Φ (X u ω) ≤ K * t :=
      intervalIntegral_le_mul_of_forall_le hK ht.le fun u ↦ hgen (X u ω)
    have hqv_le : ∫ u in (0 : ℝ)..t, 2 * a (X u ω) * ‖eucGrad Φ (X u ω)‖ ^ 2 ≤ K' * t :=
      intervalIntegral_le_mul_of_forall_le hK'.le ht.le fun u ↦ hqv (X u ω)
    have hτ_mem : (∫ u in (0 : ℝ)..t, 2 * a (X u ω) * ‖eucGrad Φ (X u ω)‖ ^ 2).toNNReal ∈
        Set.Icc (0 : ℝ≥0) T_qv :=
      ⟨bot_le, Real.toNNReal_mono hqv_le⟩
    have hW_le : W (∫ u in (0 : ℝ)..t, 2 * a (X u ω) * ‖eucGrad Φ (X u ω)‖ ^ 2).toNNReal ω ≤
        S ω :=
      le_processRunningMax_of_mem_Icc (hW_cont ω) hτ_mem
    linarith
  let Ω' : Type := EuclideanSpace ℝ (Fin d) × ℝ
  let pairMap : Ω → Ω' := fun ω ↦ (X t ω, S ω)
  have hpair_meas : Measurable pairMap := (h.measurable_X t).prodMk hS_meas
  let P' : Measure Ω' := (P x).map pairMap
  let X't : Ω' → EuclideanSpace ℝ (Fin d) := Prod.fst
  let St : Ω' → ℝ := fun ω' ↦ max ω'.2 0
  have hSt_meas : Measurable St := measurable_snd.max measurable_const
  have hP'_prob : IsProbabilityMeasure P' :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨Ω', inferInstance, P', X't, St, hP'_prob, measurable_fst, ?_, hSt_meas,
    fun _ ↦ le_max_right _ 0, ?_, ?_⟩
  · exact Measure.map_map measurable_fst hpair_meas
  · intro u hu
    rw [Measure.map_apply hpair_meas (measurableSet_le measurable_const hSt_meas)]
    have hpre : pairMap ⁻¹' {ω' : Ω' | u ≤ St ω'} = {ω | u ≤ S ω} := by
      ext ω
      simp only [pairMap, St, mem_preimage, mem_ofPred_eq, max_eq_left (hS_nn ω)]
    rw [hpre, hS_tail u hu]
  · have hset_meas : MeasurableSet {ω' : Ω' | Φ (X't ω') ≤ Φ x + K * t + St ω'} :=
      measurableSet_le (hΦ.continuous.measurable.comp measurable_fst)
        (measurable_const.add hSt_meas)
    rw [ae_map_iff hpair_meas.aemeasurable hset_meas]
    filter_upwards [hdom_ae] with ω hω
    simpa only [pairMap, X't, St, max_eq_left (hS_nn ω)] using hω

end DDSRunningMaxCoupling

end ProbabilityTheory

end
