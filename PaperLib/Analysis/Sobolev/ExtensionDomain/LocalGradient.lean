module

public import PaperLib.Analysis.Sobolev.ExtensionDomain.SetFunction
public import PaperLib.MeasureTheory.Covering.Quasiadditive

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quasiadditivity and Small-Ball Local Gradient Estimates for `Sobolev.extensionSetFn`

This module proves unconditional global `1`-quasiadditivity of `Sobolev.extensionSetFn` for all
`1 ≤ q < p < ∞`, derives local `W^{1,q}(U)` and small-ball `W^{1,q}(B(x, r))` gradient extension
estimates controlled by `Φ(U)^{1/k}` on `(p, q)`-extension domains, establishes almost-everywhere
finiteness of `upperBallDeriv (Sobolev.extensionSetFn ...)` under both `mu` and
`mu.restrict (frontier Omega)` via Besicovitch covering theory, and provides positive and vanishing
planar unit-disc witnesses for `(p, q) = (2, 1)`.

## Main declarations

* `Sobolev.isQuasiadditive_extensionSetFn`: unconditional global `1`-quasiadditivity of
  `Sobolev.extensionSetFn mu Omega p q` for `1 ≤ q < p < ∞`.
* `Sobolev.exists_gradient_le_two_mul_extensionSetFn`,
  `Sobolev.exists_gradient_ball_le_two_mul_extensionSetFn`: local `W^{1,q}(U)` and ball
  `W^{1,q}(B(x, r))` extension gradient bounds controlled by `2 * Φ(U)^{1/k} * ‖u|_{Ω ∩ U}‖`.
* `Sobolev.ae_upperBallDeriv_extensionSetFn_lt_top`,
  `Sobolev.ae_restrict_frontier_upperBallDeriv_extensionSetFn_lt_top`,
  `Sobolev.exists_smallBall_gradient_le_of_upperBallDeriv_lt_top`,
  `Sobolev.exists_smallBall_gradient_le_rpow_of_upperBallDeriv_lt_top`: almost-everywhere finiteness
  of `upperBallDeriv Φ mu` and small-ball extension gradient bounds in `mu.real (ball x r) ^ (1/k)`
  and `r ^ (n/q - n/p)` forms.
* `Sobolev.extensionSetFn_unitDisc_witnesses`,
  `Sobolev.extensionSetFn_unitDisc_disjoint_ball_eq_zero`: positive/finite/quasiadditive witness
  and disjoint-ball vanishing witness on the planar unit disc for `p = 2`, `q = 1`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

namespace Sobolev

/-! ### Section 1: Unconditional 1-Quasiadditivity of `Sobolev.extensionSetFn` -/

section QuasiadditiveAndLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma finset_sum_le_of_forall_nnreal_lt {m : ℕ} (x : Fin m → ℝ≥0∞) (y : ℝ≥0∞)
    (h : ∀ a : Fin m → ℝ≥0, (∀ i, a i = 0 ∨ (a i : ℝ≥0∞) < x i) →
      ∑ i : Fin m, (a i : ℝ≥0∞) ≤ y) :
    ∑ i : Fin m, x i ≤ y := by
  rcases eq_or_ne y ∞ with rfl | hy
  · exact le_top
  have hx_ne_top : ∀ i : Fin m, x i ≠ ∞ := by
    intro i htop
    obtain ⟨k, hk⟩ := exists_nat_gt y.toNNReal
    let a : Fin m → ℝ≥0 := fun j ↦ if j = i then (k : ℝ≥0) else 0
    have ha : ∀ j, a j = 0 ∨ (a j : ℝ≥0∞) < x j := by
      intro j
      by_cases hj : j = i
      · right
        subst hj
        simp only [a, ↓reduceIte, htop]
        exact ENNReal.natCast_lt_top k
      · left
        simp [a, hj]
    have hsum := h a ha
    have hle : ((k : ℝ≥0) : ℝ≥0∞) ≤ y := by
      have hsingle := (Finset.single_le_sum (fun j _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ a j))
        (Finset.mem_univ i)).trans hsum
      simpa only [a, ↓reduceIte] using hsingle
    have hk_le : (k : ℝ≥0) ≤ y.toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hy]
      exact hle
    exact not_lt_of_ge hk_le hk
  have heps : ∀ ε : ℝ≥0, 0 < ε → ∑ i : Fin m, x i ≤ y + (m : ℝ≥0∞) * ε := by
    intro ε hε
    let a : Fin m → ℝ≥0 := fun i ↦ if x i = 0 then 0 else (x i).toNNReal - ε
    have ha : ∀ i, a i = 0 ∨ (a i : ℝ≥0∞) < x i := by
      intro i
      by_cases h0 : x i = 0
      · left
        simp [a, h0]
      · right
        simp only [a, h0, ↓reduceIte]
        have hpos : 0 < (x i).toNNReal := ENNReal.toNNReal_pos h0 (hx_ne_top i)
        rw [← ENNReal.coe_toNNReal (hx_ne_top i), ENNReal.coe_lt_coe]
        exact tsub_lt_self hpos hε
    have hxi : ∀ i : Fin m, x i ≤ (a i : ℝ≥0∞) + ε := by
      intro i
      by_cases h0 : x i = 0
      · simp [h0]
      · simp only [a, h0, ↓reduceIte]
        rw [← ENNReal.coe_toNNReal (hx_ne_top i), ← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact le_tsub_add
    calc ∑ i : Fin m, x i
        ≤ ∑ i : Fin m, ((a i : ℝ≥0∞) + (ε : ℝ≥0∞)) := Finset.sum_le_sum fun i _ ↦ hxi i
      _ = (∑ i : Fin m, (a i : ℝ≥0∞)) + (m : ℝ≥0∞) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ y + (m : ℝ≥0∞) * ε := by
          gcongr
          exact h a ha
  have htend_inv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have htend : Tendsto (fun n : ℕ ↦ y + (m : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (y + (m : ℝ≥0∞) * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul htend_inv (Or.inr (ENNReal.natCast_ne_top m)))
  rw [mul_zero, add_zero] at htend
  refine ge_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦ ?_)
  let εn : ℝ≥0 := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  have hpos : (0 : ℝ≥0) < εn := by
    change 0 < ((n : ℝ) + 1)⁻¹
    positivity
  have hbound := heps εn hpos
  have hcast : (εn : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ :=
    (ENNReal.ofReal_coe_nnreal).symm
  rwa [hcast] at hbound

/-- **Exact `1`-quasiadditivity of `Sobolev.extensionSetFn`.** For all `1 ≤ q < p < ∞` and any
open set `Omega ⊆ E` (without boundedness or extension assumptions), `Sobolev.extensionSetFn`
is globally `1`-quasiadditive. -/
theorem isQuasiadditive_extensionSetFn {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hqp : q < p) :
    MeasureTheory.IsQuasiadditive (extensionSetFn mu Omega p q) 1 := by
  rw [MeasureTheory.isQuasiadditive_iff, MeasureTheory.isQuasiadditiveOn_iff]
  intro V hV _ m U hU hUV hdisj
  rw [one_mul]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq_top : q ≠ ∞ := hqp.ne_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hk_pos : 0 < sobolevSetFnExp p q := sobolevSetFnExp_pos Fact.out hqp hp
  refine finset_sum_le_of_forall_nnreal_lt (fun i ↦ extensionSetFn mu Omega p q (U i))
    (extensionSetFn mu Omega p q V) fun a ha ↦ ?_
  by_cases hsum0 : ∑ i : Fin m, (a i : ℝ) = 0
  · have ha0 : ∀ i : Fin m, (a i : ℝ≥0∞) = 0 := fun i ↦ by
      have hle : (a i : ℝ) ≤ ∑ j : Fin m, (a j : ℝ) :=
        Finset.single_le_sum (fun j _ ↦ (a j).coe_nonneg) (Finset.mem_univ i)
      have hai0 : (a i : ℝ) = 0 := le_antisymm (hsum0 ▸ hle) (a i).coe_nonneg
      exact_mod_cast hai0
    simp [ha0]
  have hA_pos : 0 < ∑ i : Fin m, (a i : ℝ) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ (a i).coe_nonneg) (Ne.symm hsum0)
  have hchoose : ∀ i : Fin m, ∃ ui : W1p mu Omega p,
      ui ∈ zeroOutsideSubmodule mu (U i) Omega p ∧
        (0 < a i → ‖ui‖ = 1 ∧
          (a i : ℝ≥0∞) < (gammaEnergy mu ⟨U i, hU i⟩ Omega p q ui) ^ sobolevSetFnExp p q) := by
    intro i
    by_cases hai : 0 < a i
    · have hlt : (a i : ℝ≥0∞) < extensionSetFn mu Omega p q (U i) := by
        rcases ha i with h0 | hlt
        · exact absurd hai (by simp [h0])
        · exact hlt
      rw [extensionSetFn_of_isOpen mu Omega p q (hU i)] at hlt
      obtain ⟨ui, hui⟩ := lt_iSup_iff.1 hlt
      obtain ⟨hui_mem, hui⟩ := lt_iSup_iff.1 hui
      obtain ⟨hui_norm, hui_gam⟩ := lt_iSup_iff.1 hui
      exact ⟨ui, hui_mem, fun _ ↦ ⟨hui_norm, hui_gam⟩⟩
    · exact ⟨0, (zeroOutsideSubmodule mu (U i) Omega p).zero_mem, fun h ↦ absurd h hai⟩
  choose u hu_mem hu_prop using hchoose
  let α : Fin m → ℝ := fun i ↦ ((a i : ℝ)) ^ (1 / p.toReal)
  let uSum : W1p mu Omega p := ∑ i : Fin m, α i • u i
  have huSum_mem : uSum ∈ zeroOutsideSubmodule mu V Omega p :=
    (zeroOutsideSubmodule mu V Omega p).sum_mem fun i _ ↦
      (zeroOutsideSubmodule mu V Omega p).smul_mem _
        (zeroOutsideSubmodule_mono (hUV i) (hu_mem i))
  have hnorm_pow : ‖uSum‖ ^ p.toReal = ∑ i : Fin m, (a i : ℝ) := by
    rw [norm_sum_smul_rpow_of_pairwise_disjoint hp hU hdisj hu_mem α]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hai : 0 < a i
    · have hnorm1 := (hu_prop i hai).1
      have hα_nonneg : 0 ≤ α i := Real.rpow_nonneg (a i).coe_nonneg _
      rw [abs_of_nonneg hα_nonneg, hnorm1, Real.one_rpow, mul_one]
      dsimp only [α]
      rw [one_div]
      exact Real.rpow_inv_rpow (a i).coe_nonneg hp_pos.ne'
    · have ha0 : (a i : ℝ) = 0 := le_antisymm (by exact_mod_cast not_lt.1 hai) (a i).coe_nonneg
      dsimp only [α]
      rw [ha0, Real.zero_rpow (one_div_pos.2 hp_pos).ne', abs_zero, Real.zero_rpow hp_pos.ne',
        zero_mul]
  have hnorm_uSum : ‖uSum‖ = (∑ i : Fin m, (a i : ℝ)) ^ (1 / p.toReal) := by
    calc ‖uSum‖ = (‖uSum‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [one_div]
          exact (Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne').symm
      _ = (∑ i : Fin m, (a i : ℝ)) ^ (1 / p.toReal) := by rw [hnorm_pow]
  have huSum_ne_zero : uSum ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_uSum
    exact (Real.rpow_pos_of_pos hA_pos _).ne' hnorm_uSum.symm
  have hgam_lower : ∀ v : W1p mu ⟨V, hV⟩ q,
      (W1p.value v : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ V)] W1p.value uSum →
      (∑ i : Fin m, (a i : ℝ≥0∞)) ^ (1 / q.toReal) ≤ ‖W1p.gradient v‖ₑ := by
    intro v hv
    have h_each : ∀ i : Fin m,
        (a i : ℝ≥0∞) ≤ ENNReal.ofReal (∫ x in U i, ‖W1p.gradient v x‖ ^ q.toReal ∂mu) := by
      intro i
      by_cases hai : 0 < a i
      · have hα_pos : 0 < α i := Real.rpow_pos_of_pos hai _
        let Oi : Opens E := ⟨U i, hU i⟩
        let OV : Opens E := ⟨V, hV⟩
        have hUV_opens : Oi ≤ OV := hUV i
        let vi : W1p mu Oi q := W1p.restrictL hUV_opens v
        have h_other : ∀ j : Fin m, ∀ᵐ x ∂mu.restrict ((Omega : Set E) ∩ U i),
            j ≠ i → W1p.value (u j) x = 0 := by
          intro j
          by_cases hji : j = i
          · exact Eventually.of_forall fun _ hj_ne ↦ absurd hji hj_ne
          · have hsub : (Omega : Set E) ∩ U i ⊆ (Omega : Set E) \ U j := fun x hx ↦
              ⟨hx.1, fun hxj ↦ (hdisj hji).le_bot ⟨hxj, hx.2⟩⟩
            exact (ae_restrict_of_ae_restrict_of_subset hsub
              (value_ae_eq_zero_sdiff_of_mem_zeroOutsideSubmodule (hu_mem j))).mono
              fun _ hx _ ↦ hx
        have huSum_on_i : ∀ᵐ x ∂mu.restrict ((Omega : Set E) ∩ U i),
            W1p.value uSum x = α i * W1p.value (u i) x := by
          have hsum_ae := ae_restrict_of_ae_restrict_of_subset
            (inter_subset_left : (Omega : Set E) ∩ U i ⊆ Omega)
            (W1p.value_finsetSum_ae Finset.univ fun j : Fin m ↦ α j • u j)
          have hsmul_ae : ∀ j : Fin m, ∀ᵐ x ∂mu.restrict ((Omega : Set E) ∩ U i),
              W1p.value (α j • u j) x = α j * W1p.value (u j) x := fun j ↦
            ae_restrict_of_ae_restrict_of_subset
              (inter_subset_left : (Omega : Set E) ∩ U i ⊆ Omega) (W1p.value_smul_ae (α j) (u j))
          filter_upwards [hsum_ae, ae_all_iff.2 hsmul_ae, ae_all_iff.2 h_other]
            with x hx_sum hx_smul hx_zero
          rw [hx_sum, ← hx_smul i]
          refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
          rw [hx_smul j, hx_zero j hj, mul_zero]
        have hvi_ae : (W1p.value ((α i)⁻¹ • vi) : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ U i)]
            W1p.value (u i) := by
          have h1 := ae_restrict_of_ae_restrict_of_subset
            (inter_subset_right : (Omega : Set E) ∩ U i ⊆ (Oi : Set E))
            (W1p.value_smul_ae (α i)⁻¹ vi)
          have h2 := ae_restrict_of_ae_restrict_of_subset
            (inter_subset_right : (Omega : Set E) ∩ U i ⊆ (Oi : Set E))
            (W1p.value_restrictL_ae hUV_opens v)
          have h3 := ae_restrict_of_ae_restrict_of_subset
            (inter_subset_inter_right (Omega : Set E) (hUV i)) hv
          filter_upwards [h1, h2, h3, huSum_on_i] with x hx1 hx2 hx3 hx4
          rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3, hx4, ← mul_assoc,
            inv_mul_cancel₀ hα_pos.ne', one_mul]
        have hgam_i : (a i : ℝ≥0∞) <
            (gammaEnergy mu Oi Omega p q (u i)) ^ sobolevSetFnExp p q :=
          (hu_prop i hai).2
        have hgam_le : gammaEnergy mu Oi Omega p q (u i) ≤
            ‖W1p.gradient ((α i)⁻¹ • vi)‖ₑ := by
          rw [gammaEnergy_def]
          exact iInf_le_of_le ((α i)⁻¹ • vi) (iInf_le_of_le hvi_ae le_rfl)
        have hpow_lt : (a i : ℝ≥0∞) ^ (1 / sobolevSetFnExp p q) <
            ENNReal.ofReal (α i)⁻¹ * ‖W1p.gradient vi‖ₑ := by
          have h1 := ENNReal.rpow_lt_rpow hgam_i (one_div_pos.2 hk_pos)
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hk_pos.ne', ENNReal.rpow_one] at h1
          refine h1.trans_le (hgam_le.trans ?_)
          rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, eNorm_smul,
            Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hα_pos)]
        have hmul_le : (a i : ℝ≥0∞) ^ (1 / q.toReal) ≤ ‖W1p.gradient vi‖ₑ := by
          have h_inv_eq : ENNReal.ofReal (α i) * (a i : ℝ≥0∞) ^ (1 / sobolevSetFnExp p q) =
              (a i : ℝ≥0∞) ^ (1 / q.toReal) := by
            have hα_enn : ENNReal.ofReal (α i) = (a i : ℝ≥0∞) ^ (1 / p.toReal) := by
              rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (a i).coe_nonneg
                (one_div_nonneg.2 hp_pos.le)]
            rw [hα_enn, ← ENNReal.rpow_add _ _ (by exact_mod_cast hai.ne') ENNReal.coe_ne_top,
              inv_toReal_add_one_div_sobolevSetFnExp]
          calc (a i : ℝ≥0∞) ^ (1 / q.toReal)
              = ENNReal.ofReal (α i) * (a i : ℝ≥0∞) ^ (1 / sobolevSetFnExp p q) := h_inv_eq.symm
            _ ≤ ENNReal.ofReal (α i) * (ENNReal.ofReal (α i)⁻¹ * ‖W1p.gradient vi‖ₑ) := by
                gcongr
            _ = (ENNReal.ofReal (α i) * ENNReal.ofReal (α i)⁻¹) * ‖W1p.gradient vi‖ₑ :=
                (mul_assoc _ _ _).symm
            _ = ‖W1p.gradient vi‖ₑ := by
                rw [← ENNReal.ofReal_mul hα_pos.le, mul_inv_cancel₀ hα_pos.ne',
                  ENNReal.ofReal_one, one_mul]
        have hpow_q : (a i : ℝ≥0∞) ≤ ‖W1p.gradient vi‖ₑ ^ q.toReal := by
          have h2 := ENNReal.rpow_le_rpow hmul_le hq_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h2
        have hgrad_vi : ‖W1p.gradient vi‖ₑ ^ q.toReal =
            ENNReal.ofReal (∫ x in U i, ‖W1p.gradient v x‖ ^ q.toReal ∂mu) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
          change ENNReal.ofReal (‖W1p.gradient vi‖ ^ q.toReal) =
            ENNReal.ofReal (∫ x in (Oi : Set E), ‖W1p.gradient v x‖ ^ q.toReal ∂mu)
          rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top (W1p.gradient vi)]
          congr 1
          refine setIntegral_congr_ae (hU i).measurableSet ?_
          exact ((ae_restrict_iff' (hU i).measurableSet).1
            (W1p.gradient_restrictL_ae hUV_opens v)).mono fun x hx hxUi ↦ by rw [hx hxUi]
        exact hpow_q.trans_eq hgrad_vi
      · have ha0 : (a i : ℝ≥0∞) = 0 := by
          have : a i = 0 := le_antisymm (not_lt.1 hai) bot_le
          simp [this]
        rw [ha0]
        exact zero_le
    have hint_v : IntegrableOn (fun x ↦ ‖W1p.gradient v x‖ ^ q.toReal) V mu :=
      (Lp.memLp (W1p.gradient v)).integrable_norm_rpow hq0 hq_top
    have hsum_int :
        ∑ i : Fin m, ∫ x in U i, ‖W1p.gradient v x‖ ^ q.toReal ∂mu ≤
          ∫ x in V, ‖W1p.gradient v x‖ ^ q.toReal ∂mu := by
      have hbi : ∑ i ∈ (Finset.univ : Finset (Fin m)),
            ∫ x in U i, ‖W1p.gradient v x‖ ^ q.toReal ∂mu =
          ∫ x in ⋃ i ∈ (Finset.univ : Finset (Fin m)), U i,
            ‖W1p.gradient v x‖ ^ q.toReal ∂mu := by
        refine (integral_biUnion_finset Finset.univ (fun i _ ↦ (hU i).measurableSet)
          (fun i _ j _ hij ↦ hdisj hij) fun i _ ↦ hint_v.mono_set (hUV i)).symm
      rw [hbi]
      exact setIntegral_mono_set hint_v (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (ae_of_all _ fun _ hx ↦ (iUnion₂_subset fun i _ ↦ hUV i) hx)
    have hsum_enn : ∑ i : Fin m, (a i : ℝ≥0∞) ≤ ‖W1p.gradient v‖ₑ ^ q.toReal := by
      calc ∑ i : Fin m, (a i : ℝ≥0∞)
          ≤ ∑ i : Fin m, ENNReal.ofReal (∫ x in U i, ‖W1p.gradient v x‖ ^ q.toReal ∂mu) :=
            Finset.sum_le_sum fun i _ ↦ h_each i
        _ = ENNReal.ofReal (∑ i : Fin m, ∫ x in U i, ‖W1p.gradient v x‖ ^ q.toReal ∂mu) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              setIntegral_nonneg (hU i).measurableSet fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _).symm
        _ ≤ ENNReal.ofReal (∫ x in V, ‖W1p.gradient v x‖ ^ q.toReal ∂mu) :=
            ENNReal.ofReal_le_ofReal hsum_int
        _ = ‖W1p.gradient v‖ₑ ^ q.toReal := by
            change ENNReal.ofReal (∫ x in (⟨V, hV⟩ : Opens E), ‖W1p.gradient v x‖ ^ q.toReal ∂mu) =
              ‖W1p.gradient v‖ₑ ^ q.toReal
            rw [Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top (W1p.gradient v),
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
    have hpow := ENNReal.rpow_le_rpow hsum_enn (one_div_nonneg.2 hq_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
  have hgam_V : (∑ i : Fin m, (a i : ℝ≥0∞)) ^ (1 / q.toReal) ≤
      gammaEnergy mu ⟨V, hV⟩ Omega p q uSum := by
    rw [gammaEnergy_def]
    exact le_iInf₂ hgam_lower
  have hA_enn : ∑ i : Fin m, (a i : ℝ≥0∞) = ENNReal.ofReal (∑ i : Fin m, (a i : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (a i).coe_nonneg]
    simp [ENNReal.ofReal_coe_nnreal]
  have hnorm_rest :
      ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ V, Omega.isOpen.inter hV⟩ ≤ Omega from
        inter_subset_left) uSum‖ₑ = (∑ i : Fin m, (a i : ℝ≥0∞)) ^ (1 / p.toReal) := by
    rw [enorm_restrictL_inter_of_mem_zeroOutsideSubmodule hV hp huSum_mem,
      ← ofReal_norm, hnorm_uSum, hA_enn,
      ENNReal.ofReal_rpow_of_nonneg hA_pos.le (one_div_nonneg.2 hp_pos.le)]
  have hA_enn_pos : 0 < ∑ i : Fin m, (a i : ℝ≥0∞) := by
    rw [hA_enn]
    exact ENNReal.ofReal_pos.2 hA_pos
  have hA_enn_ne_top : ∑ i : Fin m, (a i : ℝ≥0∞) ≠ ∞ := by
    rw [hA_enn]
    exact ENNReal.ofReal_ne_top
  have hdiv_le : (∑ i : Fin m, (a i : ℝ≥0∞)) ^ (1 / sobolevSetFnExp p q) ≤
      gammaEnergy mu ⟨V, hV⟩ Omega p q uSum /
        ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ V, Omega.isOpen.inter hV⟩ ≤ Omega from
          inter_subset_left) uSum‖ₑ := by
    rw [hnorm_rest]
    refine (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.rpow_pos hA_enn_pos hA_enn_ne_top).ne')
      (Or.inl (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp_pos.le)
        hA_enn_ne_top).ne)).2 ?_
    rwa [← ENNReal.rpow_add _ _ hA_enn_pos.ne' hA_enn_ne_top, add_comm,
      inv_toReal_add_one_div_sobolevSetFnExp]
  have hpow_k := ENNReal.rpow_le_rpow hdiv_le hk_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hk_pos.ne', ENNReal.rpow_one] at hpow_k
  refine hpow_k.trans ?_
  rw [extensionSetFn_eq_iSup_div hp hV]
  exact le_iSup_of_le uSum (le_iSup_of_le huSum_mem (le_iSup_of_le huSum_ne_zero le_rfl))

/-! ### Section 2: Local Gradient and Small-Ball Estimates -/

/-- **Local gradient estimate on open sets.** For `1 ≤ q < p < ∞`, if `Omega` is a
`(p, q)`-extension domain, then for every open `U` and `u ∈ zeroOutsideSubmodule mu U Omega p`,
there exists an extension `v ∈ W1p mu ⟨U, hU⟩ q` of `u|_{Ω ∩ U}` satisfying
`‖∇v‖_{L^q(U)} ≤ 2 * (Φ(U)^{1/k}).toReal * ‖u|_{Ω ∩ U}‖_{W^{1,p}}`. -/
theorem exists_gradient_le_two_mul_extensionSetFn {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hqp : q < p)
    (hExt : IsExtensionDomain mu Omega p q) {U : Set E} (hU : IsOpen U) {u : W1p mu Omega p}
    (hu : u ∈ zeroOutsideSubmodule mu U Omega p) :
    ∃ v : W1p mu ⟨U, hU⟩ q,
      (W1p.value v : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)] W1p.value u ∧
        ‖W1p.gradient v‖ ≤
          2 * ((extensionSetFn mu Omega p q U) ^ (1 / sobolevSetFnExp p q)).toReal *
            ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
              inter_subset_left) u‖ := by
  have hk_pos : 0 < sobolevSetFnExp p q := sobolevSetFnExp_pos Fact.out hqp hp
  have hΦ_top : extensionSetFn mu Omega p q U < ∞ :=
    extensionSetFn_lt_top_of_isExtensionDomain hqp.le hExt U
  have hM_top : (extensionSetFn mu Omega p q U) ^ (1 / sobolevSetFnExp p q) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hk_pos.le) hΦ_top.ne).ne
  set M : ℝ := ((extensionSetFn mu Omega p q U) ^ (1 / sobolevSetFnExp p q)).toReal
  set N : ℝ := ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
    inter_subset_left) u‖
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hN_nonneg : 0 ≤ N := norm_nonneg _
  by_cases hMN : M * N = 0
  · have hMN_zero : 2 * M * N = 0 := by linarith
    rw [hMN_zero]
    rcases subsingleton_or_nontrivial E with hsub | hnontriv
    · obtain ⟨_, hC⟩ := hExt.exists_extension
      obtain ⟨w, hw_ae, _⟩ := hC u
      let v : W1p mu ⟨U, hU⟩ q := W1p.restrictL le_top w
      refine ⟨v, ?_, ?_⟩
      · have h1 := ae_restrict_of_ae_restrict_of_subset
          (inter_subset_right : (Omega : Set E) ∩ U ⊆ U)
          (W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := ⟨U, hU⟩) le_top w)
        have h2 := ae_restrict_of_ae_restrict_of_subset
          (inter_subset_left : (Omega : Set E) ∩ U ⊆ Omega) hw_ae
        exact Filter.EventuallyEq.trans h1 h2
      · have hgrad0 : W1p.gradient v = 0 := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_zero E q (mu.restrict U)] with x hx
          rw [hx, Pi.zero_apply]
          exact Subsingleton.elim _ _
        rw [hgrad0, norm_zero]
    · have hu0 : u = 0 := by
        rcases mul_eq_zero.1 hMN with hM0 | hN0
        · have hΦ0 : extensionSetFn mu Omega p q U = 0 := by
            have hpow0 : (extensionSetFn mu Omega p q U) ^ (1 / sobolevSetFnExp p q) = 0 := by
              rw [← ENNReal.ofReal_toReal hM_top]
              change ENNReal.ofReal M = 0
              rw [hM0, ENNReal.ofReal_zero]
            rcases ENNReal.rpow_eq_zero_iff.1 hpow0 with ⟨hΦ0, _⟩ | ⟨_, hneg⟩
            · exact hΦ0
            · exact absurd hneg (not_lt.2 (one_div_nonneg.2 hk_pos.le))
          have hdisj : Disjoint U (Omega : Set E) := by
            rw [disjoint_iff_inter_eq_empty]
            by_contra hne
            exact (extensionSetFn_pos_of_inter_nonempty hp hqp hU
              (Set.nonempty_iff_ne_empty.2 hne)).ne' hΦ0
          exact eq_zero_of_mem_zeroOutsideSubmodule_of_disjoint hdisj hu
        · have hnorm0 : ‖u‖ = 0 := by
            simpa only [N, norm_restrictL_inter_of_mem_zeroOutsideSubmodule hU hp hu] using hN0
          exact norm_eq_zero.1 hnorm0
      refine ⟨0, ?_, by simp [← W1p.gradientL_apply]⟩
      subst hu0
      have h0U : (W1p.value (0 : W1p mu ⟨U, hU⟩ q) : E → ℝ) =ᵐ[mu.restrict U] 0 := by
        simpa only [← W1p.valueL_apply, map_zero] using Lp.coeFn_zero ℝ q (mu.restrict U)
      have h0Ω : (W1p.value (0 : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] 0 := by
        simpa only [← W1p.valueL_apply, map_zero] using
          Lp.coeFn_zero ℝ p (mu.restrict (Omega : Set E))
      exact Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right h0U)
        (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_left h0Ω))
  · have hMN_pos : 0 < M * N := lt_of_le_of_ne (mul_nonneg hM_nonneg hN_nonneg) (Ne.symm hMN)
    have h_enn_eq : (extensionSetFn mu Omega p q U) ^ (1 / sobolevSetFnExp p q) *
        ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
          inter_subset_left) u‖ₑ = ENNReal.ofReal (M * N) := by
      rw [← ENNReal.ofReal_toReal hM_top, ← ofReal_norm]
      change ENNReal.ofReal M * ENNReal.ofReal N = ENNReal.ofReal (M * N)
      exact (ENNReal.ofReal_mul hM_nonneg).symm
    have hlt : gammaEnergy mu ⟨U, hU⟩ Omega p q u < ENNReal.ofReal (2 * M * N) := by
      have hle := (gammaEnergy_le_extensionSetFn_mul_norm hp hqp hU hu).trans_eq h_enn_eq
      refine hle.trans_lt ?_
      rw [mul_assoc 2 M N]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hMN_pos)).2 (by linarith)
    rw [gammaEnergy_def] at hlt
    obtain ⟨v, hv⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hv_ae, hv_grad⟩ := iInf_lt_iff.1 hv
    refine ⟨v, hv_ae, ?_⟩
    rw [← ofReal_norm] at hv_grad
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hv_grad.le |> fun h ↦ by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h

/-- **Local gradient estimate on open balls.** Ball specialization of local gradient bounds. -/
theorem exists_gradient_ball_le_two_mul_extensionSetFn {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hqp : q < p)
    (hExt : IsExtensionDomain mu Omega p q) (x : E) (r : ℝ) {u : W1p mu Omega p}
    (hu : u ∈ zeroOutsideSubmodule mu (ball x r) Omega p) :
    ∃ v : W1p mu ⟨ball x r, isOpen_ball⟩ q,
      (W1p.value v : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ ball x r)] W1p.value u ∧
        ‖W1p.gradient v‖ ≤
          2 * ((extensionSetFn mu Omega p q (ball x r)) ^
            (1 / sobolevSetFnExp p q)).toReal *
            ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ ball x r,
              Omega.isOpen.inter isOpen_ball⟩ ≤ Omega from inter_subset_left) u‖ :=
  exists_gradient_le_two_mul_extensionSetFn hp hqp hExt isOpen_ball hu

/-- **Almost everywhere finiteness of `upperBallDeriv (extensionSetFn ...)` under `mu`.** -/
theorem ae_upperBallDeriv_extensionSetFn_lt_top {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hqp : q < p)
    (hExt : IsExtensionDomain mu Omega p q) :
    ∀ᵐ x ∂mu, upperBallDeriv (extensionSetFn mu Omega p q) mu x < ∞ := by
  have h := Besicovitch.ae_upperBallDeriv_lt_top_normedSpace ENNReal.one_lt_top isOpen_univ
    (MeasureTheory.isQuasiadditive_iff.1 (isQuasiadditive_extensionSetFn (Omega := Omega) hp hqp))
    (extensionSetFn_lt_top_of_isExtensionDomain hqp.le hExt Set.univ) mu
  simpa only [Measure.restrict_univ] using h

/-- Almost everywhere finiteness of `upperBallDeriv (extensionSetFn ...)` with respect to the
restricted measure `mu.restrict (frontier (Omega : Set E))`. -/
theorem ae_restrict_frontier_upperBallDeriv_extensionSetFn_lt_top {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hqp : q < p) (hExt : IsExtensionDomain mu Omega p q) :
    ∀ᵐ x ∂mu.restrict (frontier (Omega : Set E)),
      upperBallDeriv (extensionSetFn mu Omega p q) mu x < ∞ :=
  (ae_upperBallDeriv_extensionSetFn_lt_top hp hqp hExt).filter_mono ae_restrict_le

/-- **Small-ball local gradient estimate in measure form.** At every point `x`
where `upperBallDeriv (Sobolev.extensionSetFn mu Omega p q) mu x < ∞`, there exist `rx > 0` and
`Cx > 0` such that for all `0 < r < rx` and
`u ∈ zeroOutsideSubmodule mu (ball x r) Omega p`,
some `v ∈ W1p mu ⟨ball x r, isOpen_ball⟩ q` extends `u` a.e. on `Omega ∩ ball x r` with
`‖∇v‖ ≤ Cx * (mu.real (ball x r)) ^ (1 / sobolevSetFnExp p q) * ‖u|_{Ω ∩ ball x r}‖`. -/
theorem exists_smallBall_gradient_le_of_upperBallDeriv_lt_top {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hqp : q < p) (hExt : IsExtensionDomain mu Omega p q) {x : E}
    (hx : upperBallDeriv (extensionSetFn mu Omega p q) mu x < ∞) :
    ∃ (rx Cx : ℝ), 0 < rx ∧ 0 < Cx ∧
      ∀ {r : ℝ}, 0 < r → r < rx →
        ∀ u ∈ zeroOutsideSubmodule mu (ball x r) Omega p,
          ∃ v : W1p mu ⟨ball x r, isOpen_ball⟩ q,
            (W1p.value v : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ ball x r)] W1p.value u ∧
              ‖W1p.gradient v‖ ≤
                Cx * (mu.real (ball x r)) ^ (1 / sobolevSetFnExp p q) *
                  ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ ball x r,
                    Omega.isOpen.inter isOpen_ball⟩ ≤ Omega from inter_subset_left) u‖ := by
  have hk_pos : 0 < sobolevSetFnExp p q := sobolevSetFnExp_pos Fact.out hqp hp
  obtain ⟨M, rx, hM_pos, hrx_pos, hball⟩ :=
    MeasureTheory.exists_ball_le_real_mul_of_upperBallDeriv_lt_top hx
  refine ⟨rx, 2 * M ^ (1 / sobolevSetFnExp p q), hrx_pos,
    mul_pos zero_lt_two (Real.rpow_pos_of_pos hM_pos _), ?_⟩
  intro r hr0 hrrx u hu
  obtain ⟨v, hv_ae, hv_grad⟩ :=
    exists_gradient_ball_le_two_mul_extensionSetFn hp hqp hExt x r hu
  refine ⟨v, hv_ae, ?_⟩
  have hPhi_le : extensionSetFn mu Omega p q (ball x r) ≤
      ENNReal.ofReal (M * mu.real (ball x r)) := by
    refine (hball r ⟨hr0, hrrx⟩).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := mu) (x := x) (r := r)).ne,
      ← measureReal_def, ENNReal.ofReal_mul hM_pos.le]
  have hpow_le : ((extensionSetFn mu Omega p q (ball x r)) ^
      (1 / sobolevSetFnExp p q)).toReal ≤
      M ^ (1 / sobolevSetFnExp p q) * (mu.real (ball x r)) ^ (1 / sobolevSetFnExp p q) := by
    have h1 := ENNReal.rpow_le_rpow hPhi_le (one_div_nonneg.2 hk_pos.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM_pos.le measureReal_nonneg)
      (one_div_nonneg.2 hk_pos.le)] at h1
    have h2 := ENNReal.toReal_le_of_le_ofReal
      (Real.rpow_nonneg (mul_nonneg hM_pos.le measureReal_nonneg) _) h1
    rwa [Real.mul_rpow hM_pos.le measureReal_nonneg] at h2
  calc ‖W1p.gradient v‖
      ≤ 2 * ((extensionSetFn mu Omega p q (ball x r)) ^
            (1 / sobolevSetFnExp p q)).toReal *
          ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ ball x r,
            Omega.isOpen.inter isOpen_ball⟩ ≤ Omega from inter_subset_left) u‖ := hv_grad
    _ ≤ 2 * (M ^ (1 / sobolevSetFnExp p q) *
          (mu.real (ball x r)) ^ (1 / sobolevSetFnExp p q)) *
          ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ ball x r,
            Omega.isOpen.inter isOpen_ball⟩ ≤ Omega from inter_subset_left) u‖ := by gcongr
    _ = 2 * M ^ (1 / sobolevSetFnExp p q) *
          (mu.real (ball x r)) ^ (1 / sobolevSetFnExp p q) *
          ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ ball x r,
            Omega.isOpen.inter isOpen_ball⟩ ≤ Omega from inter_subset_left) u‖ := by ring

/-- **Small-ball local gradient estimate in radius-power form.** Same setting as
`Sobolev.exists_smallBall_gradient_le_of_upperBallDeriv_lt_top`, with the factor written
explicitly as `Cx * r ^ ((finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal)`. -/
theorem exists_smallBall_gradient_le_rpow_of_upperBallDeriv_lt_top {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hqp : q < p) (hExt : IsExtensionDomain mu Omega p q) {x : E}
    (hx : upperBallDeriv (extensionSetFn mu Omega p q) mu x < ∞) :
    ∃ (rx Cx : ℝ), 0 < rx ∧ 0 < Cx ∧
      ∀ {r : ℝ}, 0 < r → r < rx →
        ∀ u ∈ zeroOutsideSubmodule mu (ball x r) Omega p,
          ∃ v : W1p mu ⟨ball x r, isOpen_ball⟩ q,
            (W1p.value v : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ ball x r)] W1p.value u ∧
              ‖W1p.gradient v‖ ≤
                Cx * r ^ ((finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal) *
                  ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ ball x r,
                    Omega.isOpen.inter isOpen_ball⟩ ≤ Omega from inter_subset_left) u‖ := by
  have hk_pos : 0 < sobolevSetFnExp p q := sobolevSetFnExp_pos Fact.out hqp hp
  obtain ⟨rx, Cx, hrx_pos, hCx_pos, hsmall⟩ :=
    exists_smallBall_gradient_le_of_upperBallDeriv_lt_top hp hqp hExt hx
  have hunit_pos : 0 < mu.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos mu (0 : E) zero_lt_one).ne'
      (measure_ball_lt_top (μ := mu)).ne
  refine ⟨rx, Cx * (mu.real (ball (0 : E) 1)) ^ (1 / sobolevSetFnExp p q), hrx_pos,
    mul_pos hCx_pos (Real.rpow_pos_of_pos hunit_pos _), ?_⟩
  intro r hr0 hrrx u hu
  obtain ⟨v, hv_ae, hv_grad⟩ := hsmall hr0 hrrx u hu
  refine ⟨v, hv_ae, hv_grad.trans_eq ?_⟩
  have hvol : mu.real (ball x r) = r ^ finrank ℝ E * mu.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos mu x hr0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr0.le _), measureReal_def]
  have hrpow : (mu.real (ball x r)) ^ (1 / sobolevSetFnExp p q) =
      (mu.real (ball (0 : E) 1)) ^ (1 / sobolevSetFnExp p q) *
        r ^ ((finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal) := by
    rw [hvol, Real.mul_rpow (pow_nonneg hr0.le _) hunit_pos.le, mul_comm,
      ← Real.rpow_natCast r (finrank ℝ E), ← Real.rpow_mul hr0.le, one_div_sobolevSetFnExp_eq]
    congr 2
    ring
  rw [hrpow]
  ring

end QuasiadditiveAndLocal

/-! ### Section 3: Positive and Vanishing Planar Unit-Disc Witnesses -/

section PlanarWitnesses

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- Positive witness: on the planar unit disc `B(0, 1) ⊆ ℝ²` with exponents `(p, q) = (2, 1)`,
the extension set function `Sobolev.extensionSetFn` is strictly positive and finite on
`B(0, 1)` and globally `1`-quasiadditive. -/
theorem extensionSetFn_unitDisc_witnesses :
    let disc : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    0 < extensionSetFn volume disc 2 1 (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      extensionSetFn volume disc 2 1 (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ∞ ∧
      MeasureTheory.IsQuasiadditive (extensionSetFn volume disc 2 1) 1 := by
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2 : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let disc : Opens Plane2 := ⟨ball (0 : Plane2) 1, isOpen_ball⟩
  refine ⟨?_, ?_, ?_⟩
  · exact extensionSetFn_pos_of_inter_nonempty (by norm_num) (by norm_num) isOpen_ball
      ⟨0, mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩
  · exact extensionSetFn_lt_top_of_isExtensionDomain (by norm_num)
      isExtensionDomain_unitDisc.2.2.2 (ball (0 : Plane2) 1)
  · exact isQuasiadditive_extensionSetFn (by norm_num) (by norm_num)

/-- Vanishing witness: on the planar unit disc `B(0, 1) ⊆ ℝ²` with `(p, q) = (2, 1)`,
`Sobolev.extensionSetFn` vanishes on the disjoint ball `B((10, 0), 1)`. -/
theorem extensionSetFn_unitDisc_disjoint_ball_eq_zero :
    let disc : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    extensionSetFn volume disc 2 1 (ball (WithLp.toLp 2 ![10, 0]) 1) = 0 := by
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2 : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let x₁ : Plane2 := WithLp.toLp 2 ![10, 0]
  have hdist : 1 + 1 ≤ dist x₁ (0 : Plane2) := by
    rw [dist_zero_right]
    have hsq : ‖x₁‖ ^ 2 = 100 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [x₁]
    nlinarith [norm_nonneg x₁]
  exact extensionSetFn_eq_zero_of_disjoint (Metric.ball_disjoint_ball hdist)

end PlanarWitnesses

end Sobolev

end
