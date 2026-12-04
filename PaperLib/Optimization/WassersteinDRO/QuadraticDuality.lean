/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.QuadraticWeakDuality

import Mathlib.Topology.Order.IntermediateValue

/-!
# Strong 2-Wasserstein Duality and Discrete Worst-Case Attainment

Strong 2-Wasserstein duality, explicit worst-case discrete primal attainment, and concrete `Fin 2`
sharpness witnesses for `Optimization.quadBilinForm`:

1. **Extended-real and real strong duality**:
   `Optimization.sSup_integral_quadBilinForm_eq_sInf_Ici` on `Set.Ici (topDiagEntry D)` in `EReal`
   and `Optimization.sSup_integral_quadBilinForm_eq_sInf_Ioi` on `Set.Ioi (topDiagEntry D)` in `ℝ`
   for every `0 ≤ ε`.
2. **Explicit discrete worst-case attainment**:
   `Optimization.exists_discrete_worstCase_quadBilinForm` for `0 < ε`.
3. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses for interior attainment,
   boundary kernel-eigenspace shift, subcritical/boundary `⊤` divergence, and zero-radius collapse.

## Main declarations

- `Optimization.sSup_integral_quadBilinForm_eq_sInf_Ici`,
  `Optimization.sSup_integral_quadBilinForm_eq_sInf_Ioi`,
  `Optimization.exists_discrete_worstCase_quadBilinForm`.
- `Optimization.quadBilin_duality_interior_fin2_witness`,
  `Optimization.quadBilin_duality_boundary_kernel_fin2_witness`,
  `Optimization.quadBilin_subcritical_and_boundary_top_fin2_witness`,
  `Optimization.quadBilin_duality_zero_radius_fin2_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Optimization

section StrongDuality

private lemma ereal_le_coe_of_forall_pos {X : EReal} {L : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → X ≤ ((L + δ : ℝ) : EReal)) : X ≤ (L : EReal) := by
  cases X with
  | bot => exact bot_le
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (L + 1)) (h 1 zero_lt_one))
  | coe r => exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun δ hδ ↦
      EReal.coe_le_coe_iff.mp (h δ hδ))

private lemma bddBelow_image_quadBilinWassersteinDualObj {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) :
    BddBelow (quadBilinWassersteinDualObj Q b ξHat w ε '' Set.Ioi (topDiagEntry D)) := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  refine ⟨∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure ξHat w, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  exact integral_quadBilinForm_le_dualObj_of_gt hOrth b hw hε
    (ChanceConstrained.self_mem_wassersteinAmbiguityBall 2 Set.univ _ ε (by simp)) hlam

private lemma bddAbove_image_integral_quadBilinForm {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) :
    BddAbove ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) ε) := by
  refine ⟨quadBilinWassersteinDualObj Q b ξHat w ε (topDiagEntry D + 1), ?_⟩
  rintro _ ⟨Qmeas, hQ, rfl⟩
  exact integral_quadBilinForm_le_dualObj_of_gt hOrth b hw hε hQ (lt_add_one (topDiagEntry D))

private lemma sInf_image_Ioi_le_of_tendsto {g : ℝ → ℝ} {a L : ℝ}
    (hbdd : BddBelow (g '' Set.Ioi a)) (htend : Tendsto g (𝓝[>] a) (𝓝 L)) :
    sInf (g '' Set.Ioi a) ≤ L :=
  le_of_forall_pos_le_add fun _δ hδ ↦
    let ⟨x, hx_mem, hx_lt⟩ :=
      (eventually_mem_nhdsWithin.and (htend (Iio_mem_nhds (lt_add_of_pos_right L hδ)))).exists
    (csInf_le hbdd ⟨x, hx_mem, rfl⟩).trans hx_lt.le

private lemma sSup_integral_quadBilinForm_zero {κ : Type*} {m : ℕ} [Fintype κ]
    (Q : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξHat : κ → EuclideanSpace ℝ (Fin m)) {w : κ → ℝ} (hw : IsWeightVec w) :
    sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 0) =
      ∑ i, w i * quadBilinForm Q b (ξHat i) := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  rw [ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton
      2 Set.univ _ two_ne_zero (by simp), Set.image_singleton, csSup_singleton]
  simpa [smul_eq_mul] using integral_finiteProbMeasure ξHat hw.nonneg (quadBilinForm Q b)

private lemma coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on <;> simp_all

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {β : Type*} {l : Filter β}
    {f : α → β → ℝ} {a : α → ℝ} (hf : ∀ i, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i, f i x) l (𝓝 (∑ i, a i)) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih

private lemma continuousOn_sum_univ {α β : Type*} [Fintype α] [TopologicalSpace β]
    {f : α → β → ℝ} {s : Set β} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i, f i x) s := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih

private lemma continuousWithinAt_sum_univ {α β : Type*} [Fintype α] [TopologicalSpace β]
    {f : α → β → ℝ} {s : Set β} {x : β} (hf : ∀ i, ContinuousWithinAt (f i) s x) :
    ContinuousWithinAt (fun y ↦ ∑ i, f i y) s x := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih

private lemma exists_dualObj_zero_lt_add {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    (w : κ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, topDiagEntry D < lam ∧
      quadBilinWassersteinDualObj Q b ξHat w 0 lam <
        ∑ i, w i * quadBilinForm Q b (ξHat i) + δ := by
  have hcongr : ∀ᶠ lam : ℝ in atTop, quadBilinWassersteinDualObj Q b ξHat w 0 lam =
      ∑ i, w i * quadBilinForm Q b (ξHat i) +
        ∑ i, w i * ∑ r, (2 * D r r * matrixToEuclideanLin L (ξHat i) r +
            matrixToEuclideanLin L b r) ^ 2 / (4 * (lam - D r r)) :=
    eventually_atTop.mpr ⟨topDiagEntry D + 1, fun lam hlam ↦ by
      rw [quadBilinWassersteinDualObj_eq_closed hOrth b ξHat w 0
          (lt_of_lt_of_le (lt_add_one _) hlam),
        zero_pow two_ne_zero, mul_zero, zero_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [quadBilinClosedSup_apply, Finset.sum_add_distrib,
          ← hOrth.quadBilinForm_orth_eq, mul_add]⟩
  have hzero : Tendsto (fun lam : ℝ ↦
      ∑ i, w i * ∑ r, (2 * D r r * matrixToEuclideanLin L (ξHat i) r +
        matrixToEuclideanLin L b r) ^ 2 / (4 * (lam - D r r))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ : κ, (0 : ℝ) by simp]
    refine tendsto_sum_univ fun i ↦ ?_
    rw [show (0 : ℝ) = w i * ∑ _ : Fin m, (0 : ℝ) by simp]
    exact tendsto_const_nhds.mul (tendsto_sum_univ fun r ↦
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop.2 fun b ↦
        eventually_atTop.2 ⟨b / 4 + D r r + 1, fun x hx ↦ by linarith⟩))
  have htend_add : Tendsto (fun lam : ℝ ↦
      ∑ i, w i * quadBilinForm Q b (ξHat i) +
        ∑ i, w i * ∑ r, (2 * D r r * matrixToEuclideanLin L (ξHat i) r +
          matrixToEuclideanLin L b r) ^ 2 / (4 * (lam - D r r)))
      atTop (𝓝 (∑ i, w i * quadBilinForm Q b (ξHat i))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) htend_add) (Metric.ball_mem_nhds _ hδ))
  refine ⟨max (topDiagEntry D + 1) M, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _), ?_⟩
  have hball := Metric.mem_ball.mp (hM (max (topDiagEntry D + 1) M) (le_max_right _ _))
  rw [Real.dist_eq] at hball
  have hlt : quadBilinWassersteinDualObj Q b ξHat w 0 (max (topDiagEntry D + 1) M) -
      ∑ i, w i * quadBilinForm Q b (ξHat i) < δ :=
    (le_abs_self (quadBilinWassersteinDualObj Q b ξHat w 0 (max (topDiagEntry D + 1) M) -
      ∑ i, w i * quadBilinForm Q b (ξHat i))).trans_lt hball
  linarith

private lemma sum_div_sq_le_of_hi {κ : Type*} {m : ℕ} [Fintype κ]
    {D : Matrix (Fin m) (Fin m) ℝ} (hD : ∀ r, D r r ≤ topDiagEntry D)
    {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (c : κ → Fin m → ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : Fin m → Prop) [DecidablePred p] :
    let Ctot : ℝ := ∑ i, w i * ∑ r, c i r ^ 2
    let lamHi : ℝ := topDiagEntry D + 1 + Real.sqrt Ctot / (2 * ε)
    (1 / 4) * ∑ i, w i * ∑ r, (if p r then c i r ^ 2 / (lamHi - D r r) ^ 2 else 0) ≤ ε ^ 2 := by
  intro Ctot lamHi
  have hCtot : 0 ≤ Ctot :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
  have hgt : topDiagEntry D < lamHi := by
    have : 0 ≤ Real.sqrt Ctot / (2 * ε) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i, w i * ∑ r, (if p r then c i r ^ 2 / (lamHi - D r r) ^ 2 else 0) ≤
      Ctot / (lamHi - topDiagEntry D) ^ 2 := by
    dsimp [Ctot]; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_div_assoc, Finset.sum_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (hw i)
    split_ifs
    · exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (sub_pos.mpr hgt))
        (sq_le_sq' (by linarith [hD r, hgt]) (sub_le_sub_left (hD r) lamHi))
    · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq_ge : Ctot / (4 * ε ^ 2) ≤ (lamHi - topDiagEntry D) ^ 2 := by
    rw [show lamHi - topDiagEntry D = 1 + Real.sqrt Ctot / (2 * ε) by dsimp [lamHi]; ring,
      ← show (Real.sqrt Ctot / (2 * ε)) ^ 2 = Ctot / (4 * ε ^ 2) by
        rw [div_pow, Real.sq_sqrt hCtot]; ring]
    nlinarith [div_nonneg (Real.sqrt_nonneg Ctot) (by linarith : (0 : ℝ) ≤ 2 * ε)]
  have hmul : Ctot ≤ (lamHi - topDiagEntry D) ^ 2 * (4 * ε ^ 2) :=
    (div_le_iff₀ (mul_pos zero_lt_four (sq_pos_of_pos hε))).mp hsq_ge
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ?_
  rw [show (1 / 4) * (Ctot / (lamHi - topDiagEntry D) ^ 2) =
      Ctot / (4 * (lamHi - topDiagEntry D) ^ 2) by field_simp,
    div_le_iff₀ (mul_pos zero_lt_four (sq_pos_of_pos (sub_pos.mpr hgt)))]
  linarith

private lemma exists_interior_lamStar {κ : Type*} {m : ℕ} [Fintype κ]
    {D : Matrix (Fin m) (Fin m) ℝ} (hD : ∀ r, D r r ≤ topDiagEntry D)
    {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (c : κ → Fin m → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hnot_bd : ¬ ((∀ i, w i ≠ 0 → ∀ r, D r r = topDiagEntry D → c i r = 0) ∧
      (1 / 4) * ∑ i, w i * ∑ r,
        (if D r r < topDiagEntry D then c i r ^ 2 / (topDiagEntry D - D r r) ^ 2 else 0) ≤
        ε ^ 2)) :
    ∃ lamStar : ℝ, topDiagEntry D < lamStar ∧
      (1 / 4) * ∑ i, w i * ∑ r, c i r ^ 2 / (lamStar - D r r) ^ 2 = ε ^ 2 := by
  classical
  let lamMax : ℝ := topDiagEntry D
  let lamHi : ℝ := lamMax + 1 + Real.sqrt (∑ i, w i * ∑ r, c i r ^ 2) / (2 * ε)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ i, w i * ∑ r, c i r ^ 2) / (2 * ε) :=
    div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hlamHi_gt : lamMax < lamHi := by linarith
  by_cases hcrit : ∀ i, w i ≠ 0 → ∀ r, D r r = lamMax → c i r = 0
  · have hgt_eps : ε ^ 2 < (1 / 4) * ∑ i, w i * ∑ r,
        if D r r < lamMax then c i r ^ 2 / (lamMax - D r r) ^ 2 else 0 :=
      lt_of_not_ge fun hle ↦ hnot_bd ⟨hcrit, hle⟩
    have hpsi_cont : ContinuousOn (fun lam ↦ (1 / 4) * ∑ i, w i * ∑ r,
        if D r r < lamMax then c i r ^ 2 / (lam - D r r) ^ 2 else 0) (Set.Icc lamMax lamHi) :=
      continuousOn_const.mul (continuousOn_sum_univ fun i ↦
        continuousOn_const.mul (continuousOn_sum_univ fun r ↦ by
          by_cases hr : D r r < lamMax
          · simp only [hr, ↓reduceIte]
            exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
              fun x hx ↦ pow_ne_zero 2 (sub_pos.mpr (hr.trans_le hx.1)).ne'
          · simp only [hr, ↓reduceIte]; exact continuousOn_const))
    obtain ⟨lamStar, hmem, hEq⟩ := intermediate_value_Icc' hlamHi_gt.le hpsi_cont
      ⟨sum_div_sq_le_of_hi hD hw c hε (fun r ↦ D r r < lamMax), hgt_eps.le⟩
    refine ⟨lamStar, lt_of_le_of_ne hmem.1 fun h ↦ hgt_eps.ne (h ▸ hEq).symm, ?_⟩
    rw [← hEq]; refine congr_arg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hwi : w i = 0
    · simp [hwi]
    · refine congr_arg (w i * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      by_cases hr : D r r < lamMax
      · simp [hr]
      · simp [hr, hcrit i hwi r (le_antisymm (hD r) (not_lt.mp hr))]
  · push Not at hcrit; obtain ⟨i₀, hi₀_ne, r₀, hr₀_eq, hr₀_ne⟩ := hcrit
    have hi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw i₀) hi₀_ne.symm
    let c₀ : ℝ := c i₀ r₀
    let delta : ℝ := min ((lamHi - lamMax) / 2) (Real.sqrt (w i₀) * |c₀| / (2 * ε))
    have hdelta_pos : 0 < delta := lt_min (by linarith)
      (div_pos (mul_pos (Real.sqrt_pos.mpr hi₀_pos) (abs_pos.mpr hr₀_ne)) (by linarith))
    let lamLo : ℝ := lamMax + delta
    have hlamLo_gt : lamMax < lamLo := lt_add_of_pos_right lamMax hdelta_pos
    let psi : ℝ → ℝ := fun lam ↦ (1 / 4) * ∑ i, w i * ∑ r, c i r ^ 2 / (lam - D r r) ^ 2
    have hpsi_cont : ContinuousOn psi (Set.Icc lamLo lamHi) :=
      continuousOn_const.mul (continuousOn_sum_univ fun i ↦
        continuousOn_const.mul (continuousOn_sum_univ fun r ↦
          continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
            fun x hx ↦ pow_ne_zero 2
              (sub_pos.mpr ((hD r).trans_lt (hlamLo_gt.trans_le hx.1))).ne'))
    have hpsi_lo : ε ^ 2 ≤ psi lamLo := by
      have h1 : c₀ ^ 2 / (lamLo - D r₀ r₀) ^ 2 ≤ ∑ r, c i₀ r ^ 2 / (lamLo - D r r) ^ 2 :=
        Finset.single_le_sum (f := fun r ↦ c i₀ r ^ 2 / (lamLo - D r r) ^ 2)
          (fun r _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ r₀)
      have h2 : w i₀ * (c₀ ^ 2 / (lamLo - D r₀ r₀) ^ 2) ≤
          ∑ i, w i * ∑ r, c i r ^ 2 / (lamLo - D r r) ^ 2 :=
        (mul_le_mul_of_nonneg_left h1 (hw i₀)).trans
          (Finset.single_le_sum (f := fun i ↦ w i * ∑ r, c i r ^ 2 / (lamLo - D r r) ^ 2)
            (fun i _ ↦ mul_nonneg (hw i) (Finset.sum_nonneg fun r _ ↦
              div_nonneg (sq_nonneg _) (sq_nonneg _))) (Finset.mem_univ i₀))
      have hle_prod : delta * (2 * ε) ≤ Real.sqrt (w i₀) * |c₀| :=
        (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      have hsq_le : (delta * (2 * ε)) ^ 2 ≤ (Real.sqrt (w i₀) * |c₀|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle_prod 2
      simp only [mul_pow, Real.sq_sqrt hi₀_pos.le, sq_abs] at hsq_le
      have hle_term : ε ^ 2 ≤ (1 / 4) * (w i₀ * (c₀ ^ 2 / (lamLo - D r₀ r₀) ^ 2)) := by
        rw [show lamLo - D r₀ r₀ = delta by dsimp [lamLo]; rw [hr₀_eq]; ring,
          show (1 / 4) * (w i₀ * (c₀ ^ 2 / delta ^ 2)) = w i₀ * c₀ ^ 2 / (4 * delta ^ 2) by ring,
          le_div_iff₀ (mul_pos zero_lt_four (sq_pos_of_pos hdelta_pos))]; linarith
      exact hle_term.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    obtain ⟨lamStar, hmem, hEq⟩ := intermediate_value_Icc'
      (by have : delta ≤ (lamHi - lamMax) / 2 := min_le_left _ _; dsimp [lamLo]; linarith)
      hpsi_cont ⟨by simpa [psi] using sum_div_sq_le_of_hi hD hw c hε (fun _ ↦ True), hpsi_lo⟩
    exact ⟨lamStar, hlamLo_gt.trans_le hmem.1, hEq⟩

private lemma integral_finiteProbMeasure_shift_eq_closedSup {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    {w : κ → ℝ} (hw : IsWeightVec w) (ε lamStar : ℝ) (u : κ → Fin m → ℝ)
    (hy_sq : ∑ i,
      w i * ‖(ξHat i + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (u i))) - ξHat i‖ ^ 2 = ε ^ 2)
    (hu : ∀ i, w i ≠ 0 → ∀ r, (D r r < lamStar →
      u i r = (2 * D r r * matrixToEuclideanLin L (ξHat i) r + matrixToEuclideanLin L b r) /
        (2 * (lamStar - D r r))) ∧
      (lamStar ≤ D r r → D r r = lamStar ∧
        2 * D r r * matrixToEuclideanLin L (ξHat i) r + matrixToEuclideanLin L b r = 0)) :
    ∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure
        (fun i ↦ ξHat i + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (u i))) w =
      lamStar * ε ^ 2 + ∑ i, w i * quadBilinClosedSup L D b (ξHat i) lamStar := by
  let y : κ → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ ξHat i + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (u i))
  rw [show ∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure y w = ∑ i, w i * quadBilinForm Q b (y i) by
      simpa [smul_eq_mul] using integral_finiteProbMeasure y hw.nonneg (quadBilinForm Q b),
    show ∑ i, w i * quadBilinForm Q b (y i) =
      ∑ i, (w i * (quadBilinForm Q b (y i) - lamStar * ‖y i - ξHat i‖ ^ 2) +
        lamStar * (w i * ‖y i - ξHat i‖ ^ 2)) from Finset.sum_congr rfl fun i _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, hy_sq, add_comm]
  refine congr_arg (lamStar * ε ^ 2 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases hwi : w i = 0
  · simp [hwi]
  · rw [quadBilinForm_shift_eq_closedSup hOrth b (ξHat i) lamStar (u i) (hu i hwi)]

private lemma finiteProbMeasure_mem_wassersteinBall_of_sum_sq_le {κ : Type*} {m : ℕ} [Fintype κ]
    (ξHat y : κ → EuclideanSpace ℝ (Fin m)) {w : κ → ℝ} (hw : IsWeightVec w)
    {ε : ℝ} (hε : 0 ≤ ε) (hy_sq : ∑ i, w i * ‖y i - ξHat i‖ ^ 2 ≤ ε ^ 2) :
    finiteProbMeasure y w ∈
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) ε := by
  have : IsProbabilityMeasure (finiteProbMeasure y w) := isProbabilityMeasure_finiteProbMeasure y hw
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  have hsq_le := wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_sum y ξHat hw.nonneg
  simp only [dist_eq_norm] at hsq_le
  have hne_top :
      TauCeti.wassersteinEDist 2 (finiteProbMeasure y w) (finiteProbMeasure ξHat w) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist (hw.hasFiniteMoment_finiteProbMeasure y 2)).1
      (hw.hasFiniteMoment_finiteProbMeasure ξHat 2)
  refine ⟨inferInstance, by simp, ?_⟩
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' (hsq_le.trans hy_sq) hε).2

private lemma strong_duality_pos_core {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : κ → EuclideanSpace ℝ (Fin m)) (lamStar : ℝ),
      lamStar ∈ Set.Ici (topDiagEntry D) ∧
      finiteProbMeasure y w ∈
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) ε ∧
      ((∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure y w : ℝ) : EReal) =
        quadBilinWassersteinEDualObj Q b ξHat w ε lamStar ∧
      sInf (quadBilinWassersteinDualObj Q b ξHat w ε '' Set.Ioi (topDiagEntry D)) ≤
        ∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure y w := by
  classical
  let lamMax : ℝ := topDiagEntry D
  let c : κ → Fin m → ℝ := fun i r ↦
    2 * D r r * matrixToEuclideanLin L (ξHat i) r + matrixToEuclideanLin L b r
  have hbdd_dual := bddBelow_image_quadBilinWassersteinDualObj hOrth b ξHat hw hε.le
  by_cases hbd : (∀ i, w i ≠ 0 → ∀ r, D r r = lamMax → c i r = 0) ∧
      (1 / 4) * ∑ i, w i * ∑ r,
        (if D r r < lamMax then c i r ^ 2 / (lamMax - D r r) ^ 2 else 0) ≤ ε ^ 2
  · obtain ⟨hcrit, hpsi_le⟩ := hbd
    let psiCrit0 : ℝ := (1 / 4) * ∑ i, w i * ∑ r,
      if D r r < lamMax then c i r ^ 2 / (lamMax - D r r) ^ 2 else 0
    by_cases hm0 : m = 0
    · subst hm0
      have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
        isProbabilityMeasure_finiteProbMeasure ξHat hw
      have h0 : ∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure ξHat w = 0 := by
        simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]
      refine ⟨ξHat, topDiagEntry D, le_rfl,
        ChanceConstrained.self_mem_wassersteinAmbiguityBall 2 Set.univ _ ε (by simp), ?_, ?_⟩
      · rw [h0, topDiagEntry_zero, quadBilinWassersteinEDualObj_apply]
        simp only [zero_mul, EReal.coe_zero, zero_add]; symm
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [show quadBilinPenalizedESup Q b (ξHat i) 0 = 0 by
            rw [quadBilinPenalizedESup_apply]
            exact le_antisymm
              (iSup_le fun ξ ↦ by simp [Subsingleton.elim ξ 0])
              (le_trans (by simp) (le_iSup (fun ξ : EuclideanSpace ℝ (Fin 0) ↦
                ((quadBilinForm Q b ξ - 0 * ‖ξ - ξHat i‖ ^ 2 : ℝ) : EReal)) 0)), mul_zero]
      · rw [h0, topDiagEntry_zero]
        have ht : ContinuousWithinAt (fun lam : ℝ ↦ lam * ε ^ 2) (Set.Ioi 0) 0 :=
          (by fun_prop : Continuous fun lam : ℝ ↦ lam * ε ^ 2).continuousAt.continuousWithinAt
        rw [ContinuousWithinAt, zero_mul] at ht
        have hcongr : EqOn (fun lam : ℝ ↦ lam * ε ^ 2)
            (fun lam : ℝ ↦ quadBilinWassersteinDualObj Q b ξHat w ε lam) (Set.Ioi 0) :=
          fun lam hlam ↦ by
            dsimp only
            rw [quadBilinWassersteinDualObj_eq_closed hOrth b ξHat w ε
              (by simpa [topDiagEntry_zero] using hlam)]
            simp
        exact sInf_image_Ioi_le_of_tendsto (by simpa [topDiagEntry_zero] using hbdd_dual)
          (ht.congr' (eventuallyEq_nhdsWithin_of_eqOn hcongr))
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      let r₀ : Fin m := ⟨0, hm⟩
      have hDr₀ : D r₀ r₀ = lamMax := (topDiagEntry_of_pos D hm).symm
      let u : κ → Fin m → ℝ := fun i r ↦
        if r = r₀ then Real.sqrt (ε ^ 2 - psiCrit0)
        else if D r r < lamMax then c i r / (2 * (lamMax - D r r)) else 0
      let y : κ → EuclideanSpace ℝ (Fin m) :=
        fun i ↦ ξHat i + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (u i))
      have hy_sq : ∑ i, w i * ‖y i - ξHat i‖ ^ 2 = ε ^ 2 := by
        have hi_sq : ∀ i : κ, ‖y i - ξHat i‖ ^ 2 = (ε ^ 2 - psiCrit0) + (1 / 4) * ∑ r,
            if D r r < lamMax then c i r ^ 2 / (lamMax - D r r) ^ 2 else 0 := fun i ↦ by
          rw [hOrth.norm_sq_orth_shift (ξHat i) (u i),
            ← Finset.add_sum_erase Finset.univ (fun r ↦ u i r ^ 2) (Finset.mem_univ r₀),
            show u i r₀ ^ 2 = ε ^ 2 - psiCrit0 by
              dsimp [u]; exact Real.sq_sqrt (sub_nonneg.mpr hpsi_le),
            ← Finset.add_sum_erase Finset.univ (fun r ↦ if D r r < lamMax then
              c i r ^ 2 / (lamMax - D r r) ^ 2 else 0) (Finset.mem_univ r₀),
            ite_eq_right (by rw [hDr₀]; exact lt_irrefl _), zero_add, Finset.mul_sum]
          refine congr_arg ((ε ^ 2 - psiCrit0) + ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
          dsimp [u]; rw [ite_eq_right (Finset.mem_erase.mp hr).1]
          split_ifs with hrlt
          · have hne2 : lamMax - D r r ≠ 0 := (sub_pos.mpr hrlt).ne'; field_simp; ring
          · ring
        simp_rw [hi_sq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.sum_eq_one,
          one_mul, mul_left_comm _ (1 / 4 : ℝ), ← Finset.mul_sum]
        change (ε ^ 2 - psiCrit0) + psiCrit0 = ε ^ 2; ring
      have hint_closed : ∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure y w =
          lamMax * ε ^ 2 + ∑ i, w i * quadBilinClosedSup L D b (ξHat i) lamMax :=
        integral_finiteProbMeasure_shift_eq_closedSup hOrth b ξHat hw ε lamMax u hy_sq
          fun i hwi r ↦ ⟨fun hr ↦ by
            have hne : r ≠ r₀ := fun h ↦ (h ▸ hr).ne hDr₀
            dsimp [u, c]; simp [hne, hr],
            fun hr ↦ ⟨le_antisymm (hOrth.diag_le_topDiagEntry r) hr,
              hcrit i hwi r (le_antisymm (hOrth.diag_le_topDiagEntry r) hr)⟩⟩
      refine ⟨y, lamMax, le_rfl,
        finiteProbMeasure_mem_wassersteinBall_of_sum_sq_le ξHat y hw hε.le hy_sq.le, ?_, ?_⟩
      · rw [hint_closed, EReal.coe_add, coe_finset_sum, quadBilinWassersteinEDualObj_apply]
        refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        by_cases hwi : w i = 0
        · simp [hwi]
        · rw [EReal.coe_mul, quadBilinPenalizedESup_eq_of_eq_topDiagEntry hOrth b (ξHat i),
            ite_eq_left (hcrit i hwi)]
      · let g : ℝ → ℝ := fun lam ↦
          lam * ε ^ 2 + ∑ i, w i * quadBilinClosedSup L D b (ξHat i) lam
        have htend : Tendsto g (𝓝[>] lamMax) (𝓝 (g lamMax)) :=
          (continuousWithinAt_id.mul continuousWithinAt_const).add
            (continuousWithinAt_sum_univ fun i ↦ by
              by_cases hwi : w i = 0
              · simp [hwi, continuousWithinAt_const]
              · simp only [quadBilinClosedSup_apply]
                refine continuousWithinAt_const.mul (continuousWithinAt_sum_univ fun r ↦
                  continuousWithinAt_const.add ?_)
                by_cases hr : D r r < lamMax
                · exact continuousWithinAt_const.div (continuousWithinAt_const.mul
                    (continuousWithinAt_id.sub continuousWithinAt_const))
                    (mul_ne_zero four_ne_zero (sub_pos.mpr hr).ne')
                · have hcr0 :=
                    hcrit i hwi r (le_antisymm (hOrth.diag_le_topDiagEntry r) (not_lt.mp hr))
                  dsimp only [c] at hcr0
                  rw [hcr0]; simpa using
                    (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) _ lamMax))
        have himg_eq : quadBilinWassersteinDualObj Q b ξHat w ε '' Set.Ioi lamMax =
            g '' Set.Ioi lamMax :=
          Set.ext fun z ↦ ⟨fun ⟨lam, h, e⟩ ↦ ⟨lam, h, e ▸ (quadBilinWassersteinDualObj_eq_closed
            hOrth _ _ _ _ h).symm⟩, fun ⟨lam, h, e⟩ ↦ ⟨lam, h, e ▸
            quadBilinWassersteinDualObj_eq_closed hOrth _ _ _ _ h⟩⟩
        rw [himg_eq, hint_closed]; exact sInf_image_Ioi_le_of_tendsto (himg_eq ▸ hbdd_dual) htend
  · obtain ⟨lamStar, hlamStar_gt, hpsi_eq⟩ :=
      exists_interior_lamStar hOrth.diag_le_topDiagEntry hw.nonneg c hε hbd
    let u : κ → Fin m → ℝ := fun i r ↦ c i r / (2 * (lamStar - D r r))
    have hy_sq : ∑ i, w i *
        ‖(ξHat i + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (u i))) - ξHat i‖ ^ 2 = ε ^ 2 := by
      simp_rw [fun i ↦ show
          ‖(ξHat i + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (u i))) - ξHat i‖ ^ 2 =
          (1 / 4) * ∑ r, c i r ^ 2 / (lamStar - D r r) ^ 2 by
        rw [hOrth.norm_sq_orth_shift (ξHat i) (u i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hne : lamStar - D r r ≠ 0 :=
          (sub_pos.mpr ((hOrth.diag_le_topDiagEntry r).trans_lt hlamStar_gt)).ne'
        dsimp [u]; field_simp; norm_num, mul_left_comm _ (1 / 4 : ℝ), ← Finset.mul_sum]
      exact hpsi_eq
    have hint_dual : ∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure
        (fun i ↦ ξHat i + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (u i))) w =
        quadBilinWassersteinDualObj Q b ξHat w ε lamStar := by
      rw [quadBilinWassersteinDualObj_eq_closed hOrth b ξHat w ε hlamStar_gt]
      exact integral_finiteProbMeasure_shift_eq_closedSup hOrth b ξHat hw ε lamStar u hy_sq
        fun _ _ r ↦ ⟨fun _ ↦ rfl, fun hr ↦ False.elim (not_lt_of_ge hr
          ((hOrth.diag_le_topDiagEntry r).trans_lt hlamStar_gt))⟩
    exact ⟨_, lamStar, hlamStar_gt.le,
      finiteProbMeasure_mem_wassersteinBall_of_sum_sq_le ξHat _ hw hε.le hy_sq.le,
      hint_dual ▸ coe_quadBilinWassersteinDualObj_eq_edualObj hOrth b ξHat w ε hlamStar_gt,
      hint_dual ▸ csInf_le hbdd_dual ⟨lamStar, hlamStar_gt, rfl⟩⟩

/-- **Strong duality on `Set.Ici (topDiagEntry D)` in `EReal`** for all `0 ≤ ε`. -/
theorem sSup_integral_quadBilinForm_eq_sInf_Ici {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) :
    ((sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ
        (finiteProbMeasure ξHat w) ε) : ℝ) : EReal) =
      sInf (quadBilinWassersteinEDualObj Q b ξHat w ε '' Set.Ici (topDiagEntry D)) := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  have hP0_mem := ChanceConstrained.self_mem_wassersteinAmbiguityBall
    2 Set.univ (finiteProbMeasure ξHat w) ε (by simp)
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨lam, hlam, rfl⟩
    cases hD : quadBilinWassersteinEDualObj Q b ξHat w ε lam with
    | top => exact le_top
    | bot =>
        have hle := integral_quadBilinForm_le_edualObj Q b hw hε hP0_mem
          (hOrth.topDiagEntry_nonneg.trans hlam)
        rw [hD] at hle; exact False.elim (not_lt_of_ge hle (EReal.bot_lt_coe _))
    | coe Dval =>
        refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image _ ⟨_, hP0_mem⟩) ?_)
        rintro _ ⟨Qmeas, hQ, rfl⟩
        exact EReal.coe_le_coe_iff.mp ((integral_quadBilinForm_le_edualObj
          Q b hw hε hQ (hOrth.topDiagEntry_nonneg.trans hlam)).trans_eq hD)
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · rw [sSup_integral_quadBilinForm_zero Q b ξHat hw]
      refine ereal_le_coe_of_forall_pos fun δ hδ ↦
        let ⟨lam, hlam_gt, hlt⟩ := exists_dualObj_zero_lt_add hOrth b ξHat w hδ
        ((coe_quadBilinWassersteinDualObj_eq_edualObj hOrth b ξHat w 0 hlam_gt) ▸
          sInf_le (s := quadBilinWassersteinEDualObj Q b ξHat w 0 '' Set.Ici (topDiagEntry D))
            ⟨lam, hlam_gt.le, rfl⟩).trans (EReal.coe_le_coe_iff.mpr hlt.le)
    · obtain ⟨y, lamStar, hlamStar_mem, hy_mem, hy_edual, _⟩ :=
        strong_duality_pos_core hOrth b ξHat hw hε_pos
      have hmem : quadBilinWassersteinEDualObj Q b ξHat w ε lamStar ∈
          quadBilinWassersteinEDualObj Q b ξHat w ε '' Set.Ici (topDiagEntry D) :=
        ⟨lamStar, hlamStar_mem, rfl⟩
      exact (hy_edual ▸ sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr
        (le_csSup (bddAbove_image_integral_quadBilinForm hOrth b ξHat hw hε) ⟨_, hy_mem, rfl⟩))

/-- **Strong duality on `Set.Ioi (topDiagEntry D)` in `ℝ`** for all `0 ≤ ε`. -/
theorem sSup_integral_quadBilinForm_eq_sInf_Ioi {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ
        (finiteProbMeasure ξHat w) ε) =
      sInf (quadBilinWassersteinDualObj Q b ξHat w ε '' Set.Ioi (topDiagEntry D)) := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  have hP0_mem := ChanceConstrained.self_mem_wassersteinAmbiguityBall
    2 Set.univ (finiteProbMeasure ξHat w) ε (by simp)
  refine le_antisymm (le_csInf ⟨_, topDiagEntry D + 1, lt_add_one _, rfl⟩ ?_) ?_
  · rintro _ ⟨lam, hlam, rfl⟩
    refine csSup_le (Set.Nonempty.image _ ⟨_, hP0_mem⟩) ?_
    rintro _ ⟨Qmeas, hQ, rfl⟩
    exact integral_quadBilinForm_le_dualObj_of_gt hOrth b hw hε hQ hlam
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · rw [sSup_integral_quadBilinForm_zero Q b ξHat hw]
      refine le_of_forall_pos_le_add fun δ hδ ↦
        let ⟨lam, hlam_gt, hlt⟩ := exists_dualObj_zero_lt_add hOrth b ξHat w hδ
        (csInf_le (bddBelow_image_quadBilinWassersteinDualObj hOrth b ξHat hw le_rfl)
          ⟨lam, hlam_gt, rfl⟩).trans hlt.le
    · obtain ⟨y, _, _, hy_mem, _, hy_inf⟩ := strong_duality_pos_core hOrth b ξHat hw hε_pos
      exact hy_inf.trans (le_csSup (bddAbove_image_integral_quadBilinForm hOrth b ξHat hw hε)
        ⟨_, hy_mem, rfl⟩)

/-- **Explicit discrete worst-case attainment** for every positive radius `0 < ε`. -/
theorem exists_discrete_worstCase_quadBilinForm {κ : Type*} {m : ℕ} [Fintype κ]
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b : EuclideanSpace ℝ (Fin m)) (ξHat : κ → EuclideanSpace ℝ (Fin m))
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : κ → EuclideanSpace ℝ (Fin m),
      finiteProbMeasure y w ∈
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ
          (finiteProbMeasure ξHat w) ε ∧
      ∫ ξ, quadBilinForm Q b ξ ∂finiteProbMeasure y w =
        sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
          ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ
            (finiteProbMeasure ξHat w) ε) := by
  obtain ⟨y, _, _, hy_mem, _, hy_inf⟩ := strong_duality_pos_core hOrth b ξHat hw hε
  refine ⟨y, hy_mem, le_antisymm
    (le_csSup (bddAbove_image_integral_quadBilinForm hOrth b ξHat hw hε.le) ⟨_, hy_mem, rfl⟩)
    ((sSup_integral_quadBilinForm_eq_sInf_Ioi hOrth b ξHat hw hε.le).symm ▸ hy_inf)⟩

end StrongDuality

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma isOrthDiagPSD_diagonal_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    IsOrthDiagPSD (Matrix.diagonal ![a, b]) 1 (Matrix.diagonal ![a, b]) := by
  refine ⟨by simp, Matrix.isDiag_diagonal _, fun r ↦ ?_, fun r s hrs ↦ ?_, by simp⟩
  · fin_cases r <;> simpa using ‹_›
  · fin_cases r <;> fin_cases s <;> simp_all

/-- Concrete `Fin 2` interior attainment witness (`Q = diag(2, 1)`, `b = !₂[2, 0]`, `ε = 1`,
`lamStar = 3 > 2`, common value `4`). -/
theorem quadBilin_duality_interior_fin2_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let ξHat : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 0]
    let w : Fin 1 → ℝ := fun _ ↦ 1
    IsOrthDiagPSD Q L D ∧ topDiagEntry D = 2 ∧ IsWeightVec w ∧
      sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 1) = 4 ∧
      sInf (quadBilinWassersteinDualObj Q b ξHat w 1 '' Set.Ioi (topDiagEntry D)) = 4 ∧
      quadBilinWassersteinDualObj Q b ξHat w 1 3 = 4 := by
  intro Q L D b ξHat w
  have hOrth : IsOrthDiagPSD Q L D :=
    isOrthDiagPSD_diagonal_fin2 (by norm_num : (0 : ℝ) ≤ 2) zero_le_one (by norm_num)
  have hmax : topDiagEntry D = 2 := by rw [topDiagEntry_of_pos _ (by norm_num)]; simp [D]
  have hw : IsWeightVec w := ⟨fun _ ↦ zero_le_one, by simp [w]⟩
  have h3 : (3 : ℝ) ∈ Set.Ioi (topDiagEntry D) := by rw [hmax]; norm_num
  have hcs : ∀ lam : ℝ, quadBilinClosedSup L D b (ξHat 0) lam = 1 / (lam - 2) := fun lam ↦ by
    simp [quadBilinClosedSup_apply, L, D, b, ξHat]; field_simp; ring
  have hdual3 : quadBilinWassersteinDualObj Q b ξHat w 1 3 = 4 := by
    rw [quadBilinWassersteinDualObj_eq_closed hOrth b ξHat w 1 h3,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcs 3]
    simp [w]; norm_num
  have hInf_eq :
      sInf (quadBilinWassersteinDualObj Q b ξHat w 1 '' Set.Ioi (topDiagEntry D)) = 4 := by
    refine le_antisymm (hdual3 ▸ csInf_le
      (bddBelow_image_quadBilinWassersteinDualObj hOrth b ξHat hw zero_le_one) ⟨3, h3, rfl⟩)
      (le_csInf ⟨_, 3, h3, rfl⟩ ?_)
    rintro _ ⟨lam, hlam, rfl⟩
    rw [quadBilinWassersteinDualObj_eq_closed hOrth b ξHat w 1 hlam,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcs lam]
    rw [hmax] at hlam
    have hpos : 0 < lam - 2 := sub_pos.mpr hlam
    have hdiff : lam + 1 / (lam - 2) - 4 = (lam - 3) ^ 2 / (lam - 2) := by field_simp; ring
    simp only [Fin.isValue, w, one_mul, one_pow, mul_one]
    linarith [div_nonneg (sq_nonneg (lam - 3)) hpos.le, hdiff]
  exact ⟨hOrth, hmax, hw,
    (sSup_integral_quadBilinForm_eq_sInf_Ioi hOrth b ξHat hw zero_le_one).trans hInf_eq,
    hInf_eq, hdual3⟩

/-- Concrete `Fin 2` boundary kernel-eigenspace shift witness (`Q = diag(2, 0)`, `b = !₂[0, 1]`,
`ε = 1`, `lamStar = 2 = topDiagEntry D`, common value `17 / 8`). -/
theorem quadBilin_duality_boundary_kernel_fin2_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let ξHat : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 0]
    let w : Fin 1 → ℝ := fun _ ↦ 1
    IsOrthDiagPSD Q L D ∧ topDiagEntry D = 2 ∧
      ((sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 1) : ℝ) :
        EReal) = ((17 / 8 : ℝ) : EReal) ∧
      quadBilinWassersteinEDualObj Q b ξHat w 1 2 = ((17 / 8 : ℝ) : EReal) := by
  intro Q L D b ξHat w
  have hOrth : IsOrthDiagPSD Q L D :=
    isOrthDiagPSD_diagonal_fin2 (by norm_num : (0 : ℝ) ≤ 2) le_rfl (by norm_num)
  have hmax : topDiagEntry D = 2 := by rw [topDiagEntry_of_pos _ (by norm_num)]; simp [D]
  have hw : IsWeightVec w := ⟨fun _ ↦ zero_le_one, by simp [w]⟩
  have hcs : ∀ lam : ℝ, quadBilinClosedSup L D b (ξHat 0) lam = 1 / (4 * lam) := fun lam ↦ by
    simp [quadBilinClosedSup_apply, L, D, b, ξHat]
  have hpen := quadBilinPenalizedESup_eq_of_eq_topDiagEntry hOrth b (ξHat 0)
  rw [hmax] at hpen
  have hdual2 : quadBilinWassersteinEDualObj Q b ξHat w 1 2 = ((17 / 8 : ℝ) : EReal) := by
    rw [quadBilinWassersteinEDualObj_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hpen,
      ite_eq_left (fun r hr ↦ by fin_cases r <;> simp [L, D, b, ξHat] at hr ⊢), hcs 2]
    simp only [Fin.isValue, w, EReal.coe_one, one_mul, one_pow, mul_one, ← EReal.coe_add]
    norm_num
  refine ⟨hOrth, hmax, ?_, hdual2⟩
  rw [sSup_integral_quadBilinForm_eq_sInf_Ici hOrth b ξHat hw zero_le_one]
  refine le_antisymm (hdual2 ▸ sInf_le ⟨2, hmax ▸ le_rfl, rfl⟩) (le_sInf ?_)
  rintro _ ⟨lam, hlam, rfl⟩
  rw [hmax] at hlam
  rcases eq_or_lt_of_le hlam with rfl | hgt
  · exact hdual2.ge
  · rw [quadBilinWassersteinEDualObj_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton,
      quadBilinPenalizedESup_eq_quadBilinClosedSup hOrth b (ξHat 0) (hmax ▸ hgt), hcs lam]
    simp only [w, EReal.coe_one, one_mul, one_pow, mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hpos : 0 < 8 * lam := by linarith
    have hdiff : lam + 1 / (4 * lam) - 17 / 8 = (lam - 2) * (8 * lam - 1) / (8 * lam) := by
      field_simp; ring
    linarith [div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ lam - 2)
      (by linarith : (0 : ℝ) ≤ 8 * lam - 1)) hpos.le, hdiff]

/-- Concrete `Fin 2` subcritical (`lam = 1 < 2`) and critical-boundary (`lam = 2`) blow-up
witness. -/
theorem quadBilin_subcritical_and_boundary_top_fin2_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    IsOrthDiagPSD Q L D ∧ topDiagEntry D = 2 ∧
      quadBilinPenalizedESup Q b ξ₀ 1 = ⊤ ∧ quadBilinPenalizedESup Q b ξ₀ 2 = ⊤ := by
  intro Q L D b ξ₀
  have hOrth : IsOrthDiagPSD Q L D :=
    isOrthDiagPSD_diagonal_fin2 (by norm_num : (0 : ℝ) ≤ 2) zero_le_one (by norm_num)
  have hmax : topDiagEntry D = 2 := by rw [topDiagEntry_of_pos _ (by norm_num)]; simp [D]
  refine ⟨hOrth, hmax, quadBilinPenalizedESup_eq_top_of_lt_topDiagEntry (by norm_num) hOrth b ξ₀
    (by rw [hmax]; norm_num), ?_⟩
  have hcrit := quadBilinPenalizedESup_eq_of_eq_topDiagEntry hOrth b ξ₀
  rw [hmax] at hcrit
  refine hcrit.trans (ite_eq_right fun hfor ↦ False.elim ?_)
  have h0 := hfor 0 (by simp [D])
  simp [L, b, ξ₀] at h0

/-- Concrete `Fin 2` zero-radius collapse witness (`ε = 0`, `Q = D = diag(2, 1)`, `b = !₂[2, 0]`,
`ξHat 0 = !₂[1, 1]`, common value `5`). -/
theorem quadBilin_duality_zero_radius_fin2_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let ξHat : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    let w : Fin 1 → ℝ := fun _ ↦ 1
    IsOrthDiagPSD Q L D ∧ topDiagEntry D = 2 ∧
      sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
        ChanceConstrained.wassersteinAmbiguityBall
          2 Set.univ (finiteProbMeasure ξHat w) 0) = 5 ∧
      sInf (quadBilinWassersteinDualObj Q b ξHat w 0 '' Set.Ioi (topDiagEntry D)) = 5 := by
  intro Q L D b ξHat w
  have hOrth : IsOrthDiagPSD Q L D :=
    isOrthDiagPSD_diagonal_fin2 (by norm_num : (0 : ℝ) ≤ 2) zero_le_one (by norm_num)
  have hmax : topDiagEntry D = 2 := by rw [topDiagEntry_of_pos _ (by norm_num)]; simp [D]
  have hw : IsWeightVec w := ⟨fun _ ↦ zero_le_one, by simp [w]⟩
  have hsSup_eq : sSup ((fun Qmeas ↦ ∫ ξ, quadBilinForm Q b ξ ∂Qmeas) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 0) = 5 := by
    rw [sSup_integral_quadBilinForm_zero Q b ξHat hw]
    simp [quadBilinForm_apply, PiLp.inner_apply, Q, b, ξHat, w, Matrix.mulVec_diagonal]; norm_num
  exact ⟨hOrth, hmax, hsSup_eq,
    (sSup_integral_quadBilinForm_eq_sInf_Ioi hOrth b ξHat hw le_rfl).symm.trans hsSup_eq⟩

end Witnesses

end Optimization
