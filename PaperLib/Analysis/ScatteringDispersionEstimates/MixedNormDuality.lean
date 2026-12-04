module

public import PaperLib.Analysis.ScatteringDispersionEstimates.Strichartz

import TauCeti.Analysis.InnerProductSpace.ExtremalRpow
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SpanningSets

/-!
# Mixed-Norm Duality and Direct Homogeneous Strichartz Estimates

This module establishes mixed-norm $L^q_t L^r_x$ duality for $L^2$-valued curves on $\sigma$-finite
measure spaces and upgrades the weak bilinear `TT*` homogeneous Strichartz estimates of
`PaperLib.Analysis.ScatteringDispersionEstimates.Strichartz` to direct mixed-norm homogeneous
Strichartz estimates and full-time two-pair $T_{q_1, r_1} T_{q_2, r_2}^*$ bounds.

## Main declarations

* `TauCeti.eLpNorm_mixed_le_of_forall_enorm_integral_inner_le`: mixed-norm duality lifting a weak
  pairing bound `‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ ≤ C * ‖G‖_{L^p_t L^{r'}_x}` to the direct mixed-norm bound
  `‖t ↦ ‖u t‖_{L^r(μ)}‖_{L^q(ℝ)} ≤ C` for `1 < q < ∞` and `1 < r < ∞`.
* `TauCeti.HasDispersiveDecay.exists_eLpNorm_mixed_apply_le`: direct mixed-norm homogeneous
  Strichartz estimate `‖U(·) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂` for any non-endpoint `σ`-admissible pair
  `(q, r)` with `2 < q < ∞` and `r < ∞`.
* `TauCeti.HasDispersiveDecay.exists_eLpNorm_mixed_apply_integral_adjoint_le`: full-time two-pair
  `T_{q₁, r₁} T_{q₂, r₂}^*` bound between any two non-endpoint `σ`-admissible pairs.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct Topology

namespace TauCeti

/-! ### Jointly measurable representatives and mixed-norm duality -/

section MixedNormDuality

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Every almost everywhere strongly measurable curve `u : ℝ → Lp ℂ 2 μ` with uniformly bounded
`L²` norm admits a strongly measurable representative `h : ℝ × X → ℂ` whose time slices agree with
`u t` almost everywhere for almost every `t : ℝ`. -/
private theorem exists_stronglyMeasurable_prod_ae_eq [SigmaFinite μ]
    {u : ℝ → Lp ℂ 2 μ} (hu : AEStronglyMeasurable u volume) {B : ℝ}
    (hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖u t‖ ≤ B) :
    ∃ h : ℝ × X → ℂ, StronglyMeasurable h ∧
      ∀ᵐ t ∂(volume : Measure ℝ), (fun x ↦ h (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
  have hslab (N : ℕ) :
      ∃ hN : ℝ × X → ℂ, StronglyMeasurable hN ∧
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) N)),
          (fun x ↦ hN (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
    set ρ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-(N : ℝ)) N)
    have : IsFiniteMeasure ρ := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
    have huρ : MemLp u 2 ρ :=
      (memLp_top_of_bound hu.restrict B (ae_restrict_of_ae hbound)).mono_exponent le_top
    have hex (n : ℕ) : ∃ φ : SimpleFunc ℝ (Lp ℂ 2 μ),
        eLpNorm (u - ⇑φ) 2 ρ < (2 : ℝ≥0∞)⁻¹ ^ n := by
      have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ n :=
        ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
      obtain ⟨φ, hφ, _⟩ := huρ.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top hpos.ne'
      exact ⟨φ, hφ⟩
    choose φ hφ using hex
    let valRep (v : Lp ℂ 2 μ) : X → ℂ := (Lp.aestronglyMeasurable v).mk v
    have hvalMeas (v : Lp ℂ 2 μ) : StronglyMeasurable (valRep v) :=
      (Lp.aestronglyMeasurable v).stronglyMeasurable_mk
    have hvalAe (v : Lp ℂ 2 μ) : (v : X → ℂ) =ᵐ[μ] valRep v :=
      (Lp.aestronglyMeasurable v).ae_eq_mk
    let g (n : ℕ) : ℝ × X → ℂ := fun p ↦
      ∑ v ∈ (φ n).range, ((φ n) ⁻¹' {v}).indicator (fun _ ↦ valRep v p.2) p.1
    have hgMeas (n : ℕ) : StronglyMeasurable (g n) := by
      have heq : g n = ∑ v ∈ (φ n).range,
          (((φ n) ⁻¹' {v}) ×ˢ (univ : Set X)).indicator (fun p : ℝ × X ↦ valRep v p.2) := by
        ext ⟨t, x⟩
        simp only [g, Finset.sum_apply]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases ht : t ∈ (φ n) ⁻¹' {v} <;> simp [ht]
      rw [heq]
      refine Finset.stronglyMeasurable_sum _ fun v _ ↦ ?_
      exact ((hvalMeas v).comp_measurable measurable_snd).indicator
        (((φ n).measurableSet_fiber v).prod MeasurableSet.univ)
    have hgSlice (n : ℕ) (t : ℝ) : (fun x ↦ g n (t, x)) =ᵐ[μ] ((φ n t : Lp ℂ 2 μ) : X → ℂ) := by
      have hpoint : ∀ x, g n (t, x) = valRep (φ n t) x := fun x ↦ by
        simp only [g]
        rw [Finset.sum_eq_single (φ n t)]
        · simp
        · intro v _ hne
          simp [Set.indicator_of_notMem, Ne.symm hne]
        · intro hnot
          exact absurd ((φ n).mem_range_self t) hnot
      simp_rw [hpoint]
      exact (hvalAe (φ n t)).symm
    have hdiff_eLpNorm (n m : ℕ) :
        eLpNorm (fun p ↦ g n p - g m p) 2 (ρ.prod μ) = eLpNorm (⇑(φ n) - ⇑(φ m)) 2 ρ := by
      have hm : AEStronglyMeasurable (fun p : ℝ × X ↦ g n p - g m p) (ρ.prod μ) :=
        ((hgMeas n).sub (hgMeas m)).aestronglyMeasurable
      rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hm,
        ← eLpNorm_eNorm _ ((φ n).aestronglyMeasurable.sub (φ m).aestronglyMeasurable)]
      refine eLpNorm_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hsub : (fun x ↦ g n (t, x) - g m (t, x)) =ᵐ[μ]
          ((φ n t - φ m t : Lp ℂ 2 μ) : X → ℂ) := by
        filter_upwards [hgSlice n t, hgSlice m t, Lp.coeFn_sub (φ n t) (φ m t)] with x h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2]
      exact (eLpNorm_congr_ae hsub).trans (Lp.eNorm_def (φ n t - φ m t)).symm
    have hgMem (n : ℕ) : MemLp (g n) 2 (ρ.prod μ) := by
      rw [memLp_iff, eLpNorm_prod_eq_eLpNorm_eLpNorm (hgMeas n).aestronglyMeasurable]
      have hslice : (fun t ↦ eLpNorm (fun x ↦ g n (t, x)) 2 μ) =ᵐ[ρ]
          fun t ↦ ‖φ n t‖ₑ :=
        ae_of_all _ fun t ↦ (eLpNorm_congr_ae (hgSlice n t)).trans (Lp.eNorm_def (φ n t)).symm
      rw [eLpNorm_congr_ae hslice, eLpNorm_eNorm _ (φ n).aestronglyMeasurable]
      have hφm : MemLp (φ n) 2 ρ := by
        have hsub : MemLp (u - ⇑(φ n)) 2 ρ := memLp_iff.2 ((hφ n).trans_le le_top)
        have heq : (⇑(φ n) : ℝ → Lp ℂ 2 μ) = u - (u - ⇑(φ n)) := by
          funext t
          simp
        rw [heq]
        exact huρ.sub hsub
      exact hφm.eLpNorm_lt_top
    let G (n : ℕ) : Lp ℂ 2 (ρ.prod μ) := (hgMem n).toLp (g n)
    have hφ_tendsto : Tendsto (fun n ↦ eLpNorm (u - ⇑(φ n)) 2 ρ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
        (fun _ ↦ zero_le) (fun n ↦ (hφ n).le)
    have hG_cauchy : CauchySeq G := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hε3 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by linarith)
      obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.1 hφ_tendsto) (ENNReal.ofReal (ε / 3)) hε3
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm, Lp.eNorm_def]
      have hGm : (⇑(G m - G n) : ℝ × X → ℂ) =ᵐ[ρ.prod μ] fun p ↦ g m p - g n p := by
        filter_upwards [Lp.coeFn_sub (G m) (G n), (hgMem m).coeFn_toLp, (hgMem n).coeFn_toLp]
          with p hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      rw [eLpNorm_congr_ae hGm, hdiff_eLpNorm]
      have hrew : (⇑(φ m) - ⇑(φ n) : ℝ → Lp ℂ 2 μ) = (u - ⇑(φ n)) - (u - ⇑(φ m)) := by
        funext t
        simp [sub_sub_sub_cancel_left]
      have htri : eLpNorm (⇑(φ m) - ⇑(φ n)) 2 ρ ≤
          eLpNorm (u - ⇑(φ m)) 2 ρ + eLpNorm (u - ⇑(φ n)) 2 ρ := by
        rw [hrew, add_comm]
        exact eLpNorm_sub_le one_le_two
      have hlt : eLpNorm (u - ⇑(φ m)) 2 ρ + eLpNorm (u - ⇑(φ n)) 2 ρ < ENNReal.ofReal ε := by
        calc eLpNorm (u - ⇑(φ m)) 2 ρ + eLpNorm (u - ⇑(φ n)) 2 ρ
            ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := add_le_add (hN₀ m hm) (hN₀ n hn)
          _ = ENNReal.ofReal (2 * ε / 3) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 1
              ring
          _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
      exact htri.trans_lt hlt
    obtain ⟨Glim, hGlim⟩ := cauchySeq_tendsto_of_complete hG_cauchy
    let hN : ℝ × X → ℂ := (Lp.aestronglyMeasurable Glim).mk Glim
    have hhN_meas : StronglyMeasurable hN := (Lp.aestronglyMeasurable Glim).stronglyMeasurable_mk
    have hhN_ae : (Glim : ℝ × X → ℂ) =ᵐ[ρ.prod μ] hN := (Lp.aestronglyMeasurable Glim).ae_eq_mk
    have hlim_sub : Tendsto (fun n ↦ eLpNorm (fun p ↦ g n p - hN p) 2 (ρ.prod μ)) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun n ↦ ‖G n - Glim‖ₑ) atTop (𝓝 0) := by
        have hdist : Tendsto (fun n ↦ ‖G n - Glim‖) atTop (𝓝 0) := by
          simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hGlim
        have hcomp : Tendsto (fun n ↦ ENNReal.ofReal ‖G n - Glim‖) atTop (𝓝 (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp hdist
        simpa only [ofReal_norm, ENNReal.ofReal_zero] using hcomp
      refine hnorm.congr fun n ↦ ?_
      rw [Lp.eNorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (G n) Glim, (hgMem n).coeFn_toLp, hhN_ae] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hdiff_tendsto : Tendsto
        (fun n ↦ eLpNorm (fun t ↦ eLpNorm (fun x ↦ g n (t, x) - hN (t, x)) 2 μ) 2 ρ)
        atTop (𝓝 0) :=
      hlim_sub.congr fun n ↦
        eLpNorm_prod_eq_eLpNorm_eLpNorm ((hgMeas n).sub hhN_meas).aestronglyMeasurable
    have hslice_ae : ∀ᵐ t ∂ρ, (fun x ↦ hN (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
      have hmeas_d (n : ℕ) :
          AEStronglyMeasurable (fun t ↦ eLpNorm (fun x ↦ g n (t, x) - hN (t, x)) 2 μ) ρ :=
        ((hgMeas n).sub hhN_meas).aestronglyMeasurable.eLpNorm_prod_right
      have hmeas_d_real (n : ℕ) : AEStronglyMeasurable
          (fun t ↦ (eLpNorm (fun x ↦ g n (t, x) - hN (t, x)) 2 μ).toReal) ρ :=
        (hmeas_d n).aemeasurable.ennreal_toReal.aestronglyMeasurable
      have htm1 : TendstoInMeasure ρ
          (fun n t ↦ (eLpNorm (fun x ↦ g n (t, x) - hN (t, x)) 2 μ).toReal) atTop 0 := by
        refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_tendsto
          (fun _ ↦ zero_le) fun n ↦ ?_
        simp only [sub_zero]
        refine eLpNorm_mono_eNorm (hmeas_d_real n) fun t ↦ ?_
        simp only [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      obtain ⟨ns, hns, hns_ae⟩ := htm1.exists_seq_tendsto_ae
      have htm2 : TendstoInMeasure ρ (fun k ↦ ⇑(φ (ns k))) atTop u := by
        refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
        have hsym : ∀ k, eLpNorm (⇑(φ (ns k)) - u) 2 ρ = eLpNorm (u - ⇑(φ (ns k))) 2 ρ :=
          fun k ↦ by rw [← eLpNorm_neg, neg_sub]
        simp_rw [hsym]
        exact hφ_tendsto.comp hns.tendsto_atTop
      obtain ⟨ms, hms, hms_ae⟩ := htm2.exists_seq_tendsto_ae
      have hhN_mem : ∀ᵐ t ∂ρ, MemLp (fun x ↦ hN (t, x)) 2 μ :=
        ((Lp.memLp Glim).ae_eq hhN_ae).ae_memLp_prod_right
      filter_upwards [hns_ae, hms_ae, hhN_mem] with t ht1 ht2 ht_mem
      have ht1' : Tendsto
          (fun k ↦ (eLpNorm (fun x ↦ g (ns (ms k)) (t, x) - hN (t, x)) 2 μ).toReal)
          atTop (𝓝 0) :=
        ht1.comp hms.tendsto_atTop
      have hdist_zero : eLpNorm (fun x ↦ hN (t, x) - u t x) 2 μ = 0 := by
        refine le_antisymm ?_ zero_le
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        rw [zero_add]
        have hε2 : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.2 hε)
        have hev1 : ∀ᶠ k in atTop,
            (eLpNorm (fun x ↦ g (ns (ms k)) (t, x) - hN (t, x)) 2 μ).toReal < (ε : ℝ) / 2 :=
          ht1'.eventually (Iio_mem_nhds hε2)
        have hev2 : ∀ᶠ k in atTop, ‖φ (ns (ms k)) t - u t‖ < (ε : ℝ) / 2 := by
          have hdist : Tendsto (fun k ↦ ‖φ (ns (ms k)) t - u t‖) atTop (𝓝 0) := by
            simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 ht2
          exact hdist.eventually (Iio_mem_nhds hε2)
        obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
        have hfin1 : eLpNorm (fun x ↦ g (ns (ms k)) (t, x) - hN (t, x)) 2 μ ≠ ∞ := by
          have hgm : MemLp (fun x ↦ g (ns (ms k)) (t, x)) 2 μ :=
            (Lp.memLp (φ (ns (ms k)) t)).ae_eq (hgSlice (ns (ms k)) t).symm
          exact (hgm.sub ht_mem).eLpNorm_ne_top
        have h1 : eLpNorm (fun x ↦ hN (t, x) - g (ns (ms k)) (t, x)) 2 μ ≤
            ENNReal.ofReal ((ε : ℝ) / 2) := by
          have hneg : eLpNorm (fun x ↦ hN (t, x) - g (ns (ms k)) (t, x)) 2 μ =
              eLpNorm (fun x ↦ g (ns (ms k)) (t, x) - hN (t, x)) 2 μ := by
            rw [← eLpNorm_neg]
            congr 1 with x
            simp
          rw [hneg, ← ENNReal.ofReal_toReal hfin1]
          exact ENNReal.ofReal_le_ofReal hk1.le
        have h2 : eLpNorm (fun x ↦ g (ns (ms k)) (t, x) - u t x) 2 μ ≤
            ENNReal.ofReal ((ε : ℝ) / 2) := by
          have hae : (fun x ↦ g (ns (ms k)) (t, x) - u t x) =ᵐ[μ]
              ((φ (ns (ms k)) t - u t : Lp ℂ 2 μ) : X → ℂ) := by
            filter_upwards [hgSlice (ns (ms k)) t, Lp.coeFn_sub (φ (ns (ms k)) t) (u t)]
              with x hx1 hx2
            rw [hx2, Pi.sub_apply, hx1]
          rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hk2.le
        have htri : eLpNorm (fun x ↦ hN (t, x) - u t x) 2 μ ≤
            eLpNorm (fun x ↦ hN (t, x) - g (ns (ms k)) (t, x)) 2 μ +
              eLpNorm (fun x ↦ g (ns (ms k)) (t, x) - u t x) 2 μ := by
          have hsplit : (fun x ↦ hN (t, x) - u t x) =
              (fun x ↦ hN (t, x) - g (ns (ms k)) (t, x)) +
                (fun x ↦ g (ns (ms k)) (t, x) - u t x) := by
            funext x
            simp
          rw [hsplit]
          exact eLpNorm_add_le one_le_two
        calc eLpNorm (fun x ↦ hN (t, x) - u t x) 2 μ
            ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) :=
              htri.trans (add_le_add h1 h2)
          _ = (ε : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]
      have hsub0 := (eLpNorm_eq_zero_iff two_ne_zero).1 hdist_zero
      exact hsub0.mono fun x hx ↦ sub_eq_zero.1 hx
    exact ⟨hN, hhN_meas, hslice_ae⟩
  choose hN hhN_meas hhN_ae using hslab
  let S (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n
  let A : ℕ → Set ℝ
    | 0 => S 0
    | n + 1 => S (n + 1) \ S n
  have hA_meas (n : ℕ) : MeasurableSet (A n) := by
    cases n with
    | zero => exact measurableSet_Icc
    | succ n => exact measurableSet_Icc.diff measurableSet_Icc
  have hA_sub (n : ℕ) : A n ⊆ S n := by
    cases n with
    | zero => exact Subset.rfl
    | succ n => exact sdiff_subset
  have hA_disj : Pairwise (Disjoint on A) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
    cases n with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ n =>
      have hm_le : m ≤ n := Nat.lt_succ_iff.1 hlt
      have hSm : S m ⊆ S n := Icc_subset_Icc (by gcongr) (by gcongr)
      exact Set.disjoint_left.2 fun t htm htn ↦ htn.2 (hSm (hA_sub m htm))
  have hA_cover (t : ℝ) : ∃ n, t ∈ A n := by
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    have hmem : t ∈ S n := by
      rw [Set.mem_Icc]
      exact abs_le.1 hn
    clear hn
    induction n with
    | zero => exact ⟨0, hmem⟩
    | succ n ih =>
      by_cases hprev : t ∈ S n
      · exact ih hprev
      · exact ⟨n + 1, hmem, hprev⟩
  let h : ℝ × X → ℂ := fun p ↦
    ∑' n : ℕ, (A n ×ˢ (univ : Set X)).indicator (hN n) p
  have hh_meas : StronglyMeasurable h := by
    have hpart (K : ℕ) : StronglyMeasurable
        (fun p : ℝ × X ↦ ∑ n ∈ Finset.range K, (A n ×ˢ (univ : Set X)).indicator (hN n) p) := by
      have heq : (fun p : ℝ × X ↦ ∑ n ∈ Finset.range K,
            (A n ×ˢ (univ : Set X)).indicator (hN n) p) =
          ∑ n ∈ Finset.range K, (A n ×ˢ (univ : Set X)).indicator (hN n) := by
        ext p; simp
      rw [heq]
      exact Finset.stronglyMeasurable_sum _ fun n _ ↦
        (hhN_meas n).indicator ((hA_meas n).prod MeasurableSet.univ)
    refine stronglyMeasurable_of_tendsto atTop hpart (tendsto_pi_nhds.2 fun p ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := hA_cover p.1
    have hmem₀ : p ∈ A n₀ ×ˢ (univ : Set X) := mem_prod.2 ⟨hn₀, trivial⟩
    have hzero : ∀ n ≠ n₀, (A n ×ˢ (univ : Set X)).indicator (hN n) p = 0 := fun n hne ↦
      Set.indicator_of_notMem (fun hp : p ∈ A n ×ˢ (univ : Set X) ↦
        Set.disjoint_left.1 (hA_disj hne) hp.1 hn₀) _
    have htsum : h p = hN n₀ p := by
      simp only [h]
      rw [tsum_eq_single n₀ hzero, Set.indicator_of_mem hmem₀]
    rw [htsum]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n₀] with K hK
    rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ hzero n hne)
      (fun hnot ↦ absurd (Finset.mem_range.2 hK) hnot), Set.indicator_of_mem hmem₀]
  have hh_ae : ∀ᵐ t ∂(volume : Measure ℝ), (fun x ↦ h (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
    have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n, t ∈ S n →
        (fun x ↦ hN n (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
      rw [ae_all_iff]
      intro n
      exact (ae_restrict_iff' measurableSet_Icc).1 (hhN_ae n)
    filter_upwards [hall] with t ht
    obtain ⟨n₀, hn₀⟩ := hA_cover t
    have hzero : ∀ n ≠ n₀, ∀ x, (A n ×ˢ (univ : Set X)).indicator (hN n) (t, x) = 0 :=
      fun n hne x ↦ Set.indicator_of_notMem (fun hp : (t, x) ∈ A n ×ˢ (univ : Set X) ↦
        Set.disjoint_left.1 (hA_disj hne) hp.1 hn₀) _
    have hpt : (fun x ↦ h (t, x)) = fun x ↦ hN n₀ (t, x) := by
      funext x
      have hmem₀ : (t, x) ∈ A n₀ ×ˢ (univ : Set X) := mem_prod.2 ⟨hn₀, trivial⟩
      simp only [h]
      rw [tsum_eq_single n₀ (fun n hne ↦ hzero n hne x), Set.indicator_of_mem hmem₀]
    rw [hpt]
    exact ht n₀ (hA_sub n₀ hn₀)
  exact ⟨h, hh_meas, hh_ae⟩

/-- Given a jointly strongly measurable bounded function `f : ℝ × X → ℂ` supported on a
finite-measure rectangle `Icc (-T) T ×ˢ K`, the slice map `t ↦ (f (t, ·)).toLp : ℝ → Lp ℂ 2 μ` is
almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_slice_toLp [SigmaFinite μ]
    {T : ℝ} {K : Set X} (hK : MeasurableSet K) (hK_fin : μ K ≠ ∞)
    {f : ℝ × X → ℂ} (hf_meas : StronglyMeasurable f) {M : ℝ} (hM : ∀ p, ‖f p‖ ≤ M)
    (hsupp : ∀ p, p ∉ Icc (-T) T ×ˢ K → f p = 0)
    (hmem : ∀ t, MemLp (fun x ↦ f (t, x)) 2 μ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (hmem t).toLp (fun x ↦ f (t, x))) volume := by
  set R : Set (ℝ × X) := Icc (-T) T ×ˢ K
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod hK
  have hR_fin : ((volume : Measure ℝ).prod μ) R ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hK_fin
  have hmemInd (U : Set (ℝ × X)) (hU : MeasurableSet U) (t : ℝ) :
      MemLp (fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x)) 2 μ := by
    have hm : StronglyMeasurable (fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x)) :=
      (stronglyMeasurable_const.indicator (hU.inter hR_meas)).comp_measurable measurable_prodMk_left
    have htop : MemLp (fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x)) ∞ μ :=
      memLp_top_of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        by_cases hx : (t, x) ∈ U ∩ R
        · rw [Set.indicator_of_mem hx, norm_one]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one)
    refine htop.mono_exponent_of_measure_support_ne_top (s := K) (fun x hx ↦ ?_) hK_fin le_top
    have hnot : (t, x) ∉ U ∩ R := fun hm ↦ hx hm.2.2
    exact Set.indicator_of_notMem hnot _
  let toLpInd (U : Set (ℝ × X)) (hU : MeasurableSet U) (t : ℝ) : Lp ℂ 2 μ :=
    (hmemInd U hU t).toLp (fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x))
  have hset_meas (W : Set (ℝ × X)) (hW : MeasurableSet W) :
      AEStronglyMeasurable (toLpInd W hW) volume := by
    induction W, hW using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
    | empty =>
      have h0 : toLpInd ∅ MeasurableSet.empty = 0 := by
        funext t
        apply Lp.ext
        filter_upwards [(hmemInd ∅ MeasurableSet.empty t).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ]
          with x h1 h2
        change (toLpInd ∅ MeasurableSet.empty t : X → ℂ) x = ((0 : Lp ℂ 2 μ) : X → ℂ) x
        rw [h2]
        simpa [toLpInd] using h1
      rw [h0]
      exact aestronglyMeasurable_zero
    | basic U hU =>
      rcases hU with ⟨A, hA, B, hB, rfl⟩
      have heq : toLpInd (A ×ˢ B) (hA.prod hB) =
          (A ∩ Icc (-T) T).indicator (fun _ ↦
            indicatorConstLp 2 (hB.inter hK)
              (ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_right)) (1 : ℂ)) := by
        funext t
        apply Lp.ext
        by_cases ht : t ∈ A ∩ Icc (-T) T
        · rw [Set.indicator_of_mem ht]
          filter_upwards [(hmemInd (A ×ˢ B) (hA.prod hB) t).coeFn_toLp,
            indicatorConstLp_coeFn (p := 2) (c := (1 : ℂ))] with x h1 h2
          rw [h1, h2]
          by_cases hx : x ∈ B ∩ K
          · have hmem : (t, x) ∈ (A ×ˢ B) ∩ R := ⟨⟨ht.1, hx.1⟩, ⟨ht.2, hx.2⟩⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
          · have hnot : (t, x) ∉ (A ×ˢ B) ∩ R := fun hm ↦ hx ⟨hm.1.2, hm.2.2⟩
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]
        · rw [Set.indicator_of_notMem ht]
          filter_upwards [(hmemInd (A ×ˢ B) (hA.prod hB) t).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ]
            with x h1 h2
          have hnot : (t, x) ∉ (A ×ˢ B) ∩ R := fun hm ↦ ht ⟨hm.1.1, hm.2.1⟩
          rw [h1, h2, Set.indicator_of_notMem hnot]
          rfl
      rw [heq]
      exact aestronglyMeasurable_const.indicator (hA.inter measurableSet_Icc)
    | compl U hU ih =>
      have hdiff : toLpInd Uᶜ hU.compl = toLpInd univ MeasurableSet.univ - toLpInd U hU := by
        funext t
        apply Lp.ext
        filter_upwards [(hmemInd Uᶜ hU.compl t).coeFn_toLp,
          Lp.coeFn_sub (toLpInd univ MeasurableSet.univ t) (toLpInd U hU t),
          (hmemInd univ MeasurableSet.univ t).coeFn_toLp, (hmemInd U hU t).coeFn_toLp]
          with x h1 h2 h3 h4
        change (toLpInd Uᶜ hU.compl t : X → ℂ) x =
          ((toLpInd univ MeasurableSet.univ t - toLpInd U hU t : Lp ℂ 2 μ) : X → ℂ) x
        rw [h1, h2, Pi.sub_apply, h3, h4]
        by_cases hR : (t, x) ∈ R
        · by_cases hx : (t, x) ∈ U <;> simp [hR, hx]
        · simp [hR]
      have huniv : AEStronglyMeasurable (toLpInd univ MeasurableSet.univ) volume := by
        have heq : toLpInd univ MeasurableSet.univ =
            (Icc (-T) T).indicator (fun _ ↦ indicatorConstLp 2 hK hK_fin (1 : ℂ)) := by
          funext t
          apply Lp.ext
          by_cases ht : t ∈ Icc (-T) T
          · rw [Set.indicator_of_mem ht]
            filter_upwards [(hmemInd univ MeasurableSet.univ t).coeFn_toLp,
              indicatorConstLp_coeFn (p := 2) (c := (1 : ℂ))] with x h1 h2
            rw [h1, h2]
            by_cases hx : x ∈ K
            · have hmem : (t, x) ∈ univ ∩ R := ⟨trivial, ⟨ht, hx⟩⟩
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
            · have hnot : (t, x) ∉ univ ∩ R := fun hm ↦ hx hm.2.2
              rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]
          · rw [Set.indicator_of_notMem ht]
            filter_upwards [(hmemInd univ MeasurableSet.univ t).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ]
              with x h1 h2
            have hnot : (t, x) ∉ univ ∩ R := fun hm ↦ ht hm.2.1
            rw [h1, h2, Set.indicator_of_notMem hnot]
            rfl
        rw [heq]
        exact aestronglyMeasurable_const.indicator measurableSet_Icc
      rw [hdiff]
      exact huniv.sub ih
    | iUnion g hdisj hg ih =>
      have hlim : ∀ t, Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t)
          atTop (𝓝 (toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t)) := fun t ↦ by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        let tail (m : ℕ) : Set X := {x | (t, x) ∈ (⋃ k ≥ m, g k) ∩ R}
        have htail_meas (m : ℕ) : MeasurableSet (tail m) :=
          measurable_prodMk_left
            ((MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hg k).inter hR_meas)
        have hnorm_sq (m : ℕ) :
            ‖∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t -
                toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t‖ ^ 2 =
              (μ (tail m)).toReal := by
          rw [← Lp.integral_norm_sq_eq_norm_sq]
          have hae : (fun x ↦ ‖(∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t -
                toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t) x‖ ^ 2) =ᵐ[μ]
              (tail m).indicator (fun _ ↦ (1 : ℝ)) := by
            filter_upwards [Lp.coeFn_sub (∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t)
                (toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t),
              Lp.coeFn_fun_finsetSum (Finset.range m) (fun k ↦ toLpInd (g k) (hg k) t),
              ae_all_iff.2 fun k ↦ (hmemInd (g k) (hg k) t).coeFn_toLp,
              (hmemInd (⋃ k, g k) (MeasurableSet.iUnion hg) t).coeFn_toLp]
              with x hsub hsum hgk hgu
            rw [hsub, Pi.sub_apply, hsum, hgu]
            have hsum_val : ∑ k ∈ Finset.range m, (toLpInd (g k) (hg k) t : X → ℂ) x =
                ∑ k ∈ Finset.range m, (g k ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) :=
              Finset.sum_congr rfl fun k _ ↦ hgk k
            rw [hsum_val]
            by_cases hmemU : (t, x) ∈ (⋃ k, g k) ∩ R
            · have ⟨hU, hR⟩ := hmemU
              obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hU
              have huniq : ∀ k ≠ k₀, (g k ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) = 0 :=
                fun k hne ↦ Set.indicator_of_notMem
                  (fun hm : (t, x) ∈ g k ∩ R ↦ Set.disjoint_left.1 (hdisj hne) hm.1 hk₀) _
              by_cases hklt : k₀ < m
              · have hnotTail : x ∉ tail m := by
                  rintro ⟨hU', _⟩
                  simp only [mem_iUnion] at hU'
                  obtain ⟨k₁, hk₁, hgk₁⟩ := hU'
                  exact Set.disjoint_left.1 (hdisj (ne_of_gt (lt_of_lt_of_le hklt hk₁))) hgk₁ hk₀
                rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ huniq k hne)
                  (fun hnot ↦ absurd (Finset.mem_range.2 hklt) hnot),
                  Set.indicator_of_mem (show (t, x) ∈ g k₀ ∩ R from ⟨hk₀, hR⟩),
                  Set.indicator_of_mem hmemU, sub_self, norm_zero, sq, mul_zero,
                  Set.indicator_of_notMem hnotTail]
              · have hsum0 : ∑ k ∈ Finset.range m,
                    (g k ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ huniq k (ne_of_lt (lt_of_lt_of_le
                    (Finset.mem_range.1 hk) (not_lt.1 hklt)))
                have hinTail : x ∈ tail m :=
                  ⟨mem_iUnion.2 ⟨k₀, mem_iUnion.2 ⟨not_lt.1 hklt, hk₀⟩⟩, hR⟩
                rw [hsum0, Set.indicator_of_mem hmemU, zero_sub, norm_neg, norm_one, one_pow,
                  Set.indicator_of_mem hinTail]
            · have hsum0 : ∑ k ∈ Finset.range m,
                  (g k ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) = 0 :=
                Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem
                  (fun hm : (t, x) ∈ g k ∩ R ↦ hmemU ⟨mem_iUnion.2 ⟨k, hm.1⟩, hm.2⟩) _
              have hnotTail : x ∉ tail m := fun hm ↦ hmemU (by
                obtain ⟨hU', hR⟩ := hm
                simp only [mem_iUnion] at hU'
                obtain ⟨k₁, _, hgk₁⟩ := hU'
                exact ⟨mem_iUnion.2 ⟨k₁, hgk₁⟩, hR⟩)
              rw [hsum0, Set.indicator_of_notMem hmemU, sub_self, norm_zero, sq, mul_zero,
                Set.indicator_of_notMem hnotTail]
          rw [integral_congr_ae hae, integral_indicator (htail_meas m), setIntegral_const,
            smul_eq_mul, mul_one, Measure.real]
        have hanti : Antitone tail := fun m₁ m₂ hle x hx ↦ by
          obtain ⟨hU, hR⟩ := hx
          simp only [mem_iUnion] at hU
          obtain ⟨k, hk, hgk⟩ := hU
          exact ⟨mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hle.trans hk, hgk⟩⟩, hR⟩
        have hfin0 : μ (tail 0) ≠ ∞ :=
          ne_top_of_le_ne_top hK_fin (measure_mono fun x hx ↦ hx.2.2)
        have hinter : (⋂ m : ℕ, tail m) = ∅ := by
          ext x
          simp only [mem_iInter, mem_empty_iff_false, iff_false]
          intro hall
          obtain ⟨hU0, _⟩ := hall 0
          simp only [mem_iUnion] at hU0
          obtain ⟨k₀, _, hgk₀⟩ := hU0
          obtain ⟨hU1, _⟩ := hall (k₀ + 1)
          simp only [mem_iUnion] at hU1
          obtain ⟨k₁, hk₁, hgk₁⟩ := hU1
          exact Set.disjoint_left.1 (hdisj (Nat.ne_of_gt (Nat.lt_of_succ_le hk₁))) hgk₁ hgk₀
        have htend_meas : Tendsto (fun m ↦ μ (tail m)) atTop (𝓝 0) := by
          have h := tendsto_measure_iInter_atTop (fun m ↦ (htail_meas m).nullMeasurableSet)
            hanti ⟨0, hfin0⟩
          rw [hinter, measure_empty] at h
          exact h
        have htend_sq : Tendsto (fun m ↦
            ‖∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t -
                toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t‖ ^ 2) atTop (𝓝 0) := by
          simp_rw [hnorm_sq]
          have hcomp : Tendsto (fun m ↦ (μ (tail m)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
            (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_meas
          simpa only [ENNReal.toReal_zero] using hcomp
        have htend_sqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
        simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
          htend_sqrt
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ ?_) (ae_of_all _ hlim)
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ih k
  have hf_prod_mem : MemLp f 2 ((volume : Measure ℝ).prod μ) :=
    (memLp_top_of_bound hf_meas.aestronglyMeasurable M
      (ae_of_all _ hM)).mono_exponent_of_measure_support_ne_top hsupp hR_fin le_top
  have hexψ (k : ℕ) : ∃ ψ : SimpleFunc (ℝ × X) ℂ,
      eLpNorm (f - ⇑ψ) 2 ((volume : Measure ℝ).prod μ) < (2 : ℝ≥0∞)⁻¹ ^ k := by
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ k :=
      ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
    obtain ⟨ψ, hψ, _⟩ := hf_prod_mem.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top hpos.ne'
    exact ⟨ψ, hψ⟩
  choose ψ hψ using hexψ
  let ψR (k : ℕ) : ℝ × X → ℂ := R.indicator (ψ k)
  have hψR_mem (k : ℕ) (t : ℝ) : MemLp (fun x ↦ ψR k (t, x)) 2 μ := by
    have hmeas_t : StronglyMeasurable (fun x ↦ ψR k (t, x)) :=
      ((ψ k).stronglyMeasurable.indicator hR_meas).comp_measurable measurable_prodMk_left
    obtain ⟨Cψ, hCψ⟩ : ∃ Cψ : ℝ, ∀ p, ‖ψ k p‖ ≤ Cψ :=
      ⟨∑ c ∈ (ψ k).range, ‖c‖, fun p ↦
        Finset.single_le_sum (fun c _ ↦ norm_nonneg c) ((ψ k).mem_range_self p)⟩
    have htop : MemLp (fun x ↦ ψR k (t, x)) ∞ μ :=
      memLp_top_of_bound hmeas_t.aestronglyMeasurable Cψ (ae_of_all _ fun x ↦ by
        by_cases hx : (t, x) ∈ R
        · simp only [ψR, Set.indicator_of_mem hx]; exact hCψ (t, x)
        · simp only [ψR, Set.indicator_of_notMem hx, norm_zero]
          exact (norm_nonneg _).trans (hCψ (t, x)))
    refine htop.mono_exponent_of_measure_support_ne_top (s := K) (fun x hx ↦ ?_) hK_fin le_top
    have hnot : (t, x) ∉ R := fun hm ↦ hx hm.2
    exact Set.indicator_of_notMem hnot _
  let Ψ (k : ℕ) (t : ℝ) : Lp ℂ 2 μ := (hψR_mem k t).toLp (fun x ↦ ψR k (t, x))
  have hΨ_meas (k : ℕ) : AEStronglyMeasurable (Ψ k) volume := by
    have heq : Ψ k = fun t ↦ ∑ c ∈ (ψ k).range,
        c • toLpInd (⇑(ψ k) ⁻¹' {c}) ((ψ k).measurableSet_fiber c) t := by
      funext t
      apply Lp.ext
      filter_upwards [(hψR_mem k t).coeFn_toLp,
        Lp.coeFn_fun_finsetSum (ψ k).range
          (fun c ↦ c • toLpInd (⇑(ψ k) ⁻¹' {c}) ((ψ k).measurableSet_fiber c) t),
        ae_all_iff.2 fun c : (ψ k).range ↦
          Lp.coeFn_smul c.1 (toLpInd (⇑(ψ k) ⁻¹' {c.1}) ((ψ k).measurableSet_fiber c.1) t),
        ae_all_iff.2 fun c : (ψ k).range ↦
          (hmemInd (⇑(ψ k) ⁻¹' {c.1}) ((ψ k).measurableSet_fiber c.1) t).coeFn_toLp]
        with x h1 h2 h3 h4
      rw [h1, h2]
      have hsum_eq : ∑ c ∈ (ψ k).range,
          (c • toLpInd (⇑(ψ k) ⁻¹' {c}) ((ψ k).measurableSet_fiber c) t) x =
          ∑ c ∈ (ψ k).range,
            c * ((⇑(ψ k) ⁻¹' {c}) ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have h3c := h3 ⟨c, hc⟩
        have h4c := h4 ⟨c, hc⟩
        simp only [Pi.smul_apply, smul_eq_mul] at h3c ⊢
        rw [h3c, h4c]
      rw [hsum_eq]
      by_cases hR : (t, x) ∈ R
      · simp only [ψR, Set.indicator_of_mem hR]
        rw [Finset.sum_eq_single (ψ k (t, x))]
        · rw [Set.indicator_of_mem (show (t, x) ∈ (⇑(ψ k) ⁻¹' {ψ k (t, x)}) ∩ R from ⟨rfl, hR⟩),
            mul_one]
        · intro c _ hne
          rw [Set.indicator_of_notMem (fun hm : (t, x) ∈ (⇑(ψ k) ⁻¹' {c}) ∩ R ↦ hne hm.1.symm),
            mul_zero]
        · intro hnot
          exact absurd ((ψ k).mem_range_self (t, x)) hnot
      · simp only [ψR, Set.indicator_of_notMem hR]
        symm
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [Set.indicator_of_notMem (fun hm : (t, x) ∈ (⇑(ψ k) ⁻¹' {c}) ∩ R ↦ hR hm.2), mul_zero]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun c _ ↦
      (hset_meas (⇑(ψ k) ⁻¹' {c}) ((ψ k).measurableSet_fiber c)).const_smul c
  let d (k : ℕ) (t : ℝ) : ℝ≥0∞ := eLpNorm (fun x ↦ f (t, x) - ψR k (t, x)) 2 μ
  have hd_eq (k : ℕ) (t : ℝ) : ‖(hmem t).toLp (fun x ↦ f (t, x)) - Ψ k t‖ₑ = d k t := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hmem t).toLp (fun x ↦ f (t, x))) (Ψ k t),
      (hmem t).coeFn_toLp, (hψR_mem k t).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hd_meas (k : ℕ) : AEStronglyMeasurable (d k) volume :=
    (hf_meas.sub
      ((ψ k).stronglyMeasurable.indicator hR_meas)).aestronglyMeasurable.eLpNorm_prod_right
  have hd_tendsto : Tendsto (fun k ↦ eLpNorm (d k) 2 volume) atTop (𝓝 0) := by
    have hbd (k : ℕ) : eLpNorm (d k) 2 volume ≤
        eLpNorm (f - ⇑(ψ k)) 2 ((volume : Measure ℝ).prod μ) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × X ↦ f p - ψR k p)
          ((volume : Measure ℝ).prod μ) :=
        (hf_meas.sub ((ψ k).stronglyMeasurable.indicator hR_meas)).aestronglyMeasurable
      have hprod := eLpNorm_prod_eq_eLpNorm_eLpNorm (p := 2) hm
      rw [← hprod]
      refine eLpNorm_mono_eNorm hm fun p ↦ ?_
      by_cases hp : p ∈ R
      · simp [ψR, hp]
      · simp [ψR, hp, hsupp p hp]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
      (fun _ ↦ zero_le) (fun k ↦ (hbd k).trans (hψ k).le)
  have htm : TendstoInMeasure (volume : Measure ℝ) (fun k t ↦ (d k t).toReal) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_tendsto
      (fun _ ↦ zero_le) fun k ↦ ?_
    simp only [sub_zero]
    refine eLpNorm_mono_eNorm (hd_meas k).aemeasurable.ennreal_toReal.aestronglyMeasurable
      fun t ↦ ?_
    simp only [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨ns, -, hns_ae⟩ := htm.exists_seq_tendsto_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hΨ_meas (ns k)) ?_
  filter_upwards [hns_ae] with t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ht.congr fun k ↦ ?_
  rw [norm_sub_rev, ← toReal_eNorm, hd_eq]

/-- **Mixed-norm duality for `L^q_t L^r_x` (`1 < q < ∞`, `1 < r < ∞`).** Let `u : ℝ → L²(X, μ)` be
almost everywhere strongly measurable with uniformly bounded `L²` norm on a σ-finite measure space
`(X, μ)`. If `u` satisfies the weak pairing bound
`‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ ≤ C * ‖G‖_{L^p_t L^{r'}_x}` for every bounded compactly-supported test family
`G : ℝ → L²(X, μ)` vanishing outside a compact time interval `[-T, T]`, then
`‖t ↦ ‖u t‖_{L^r(μ)}‖_{L^q(ℝ)} ≤ C`. -/
theorem eLpNorm_mixed_le_of_forall_enorm_integral_inner_le [SigmaFinite μ]
    {p q : ℝ≥0} (hq : 1 < q) (hpq : p.HolderConjugate q)
    {r r' : ℝ≥0∞} [hrr' : r'.HolderConjugate r] (hr_one : 1 < r) (hr_top : r ≠ ∞)
    {u : ℝ → Lp ℂ 2 μ} (hu : AEStronglyMeasurable u volume) {B : ℝ}
    (hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖u t‖ ≤ B) {C : ℝ≥0∞}
    (hC : ∀ (G : ℝ → Lp ℂ 2 μ) (M : ℝ) (T : ℝ),
      AEStronglyMeasurable G volume →
      (∀ t, ‖G t‖ ≤ M) →
      (∀ t, t ∉ Icc (-T) T → G t = 0) →
      ‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ ≤ C * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p volume) :
    eLpNorm (fun t ↦ eLpNorm (u t) r μ) q volume ≤ C := by
  obtain ⟨h, hh_meas, hh_ae⟩ := exists_stronglyMeasurable_prod_ae_eq hu hbound
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr_one).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hr_gt1 : 1 < r.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).2 hr_one
  have hq0 : (q : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans hq).ne'
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hpq.pos.ne'
  have hrr'_symm : r.HolderConjugate r' := hrr'.symm
  let S (N : ℕ) : Set (ℝ × X) :=
    (Icc (-(N : ℝ)) N ×ˢ spanningSets μ N) ∩ {p | ‖h p‖ ≤ N}
  have hS_meas (N : ℕ) : MeasurableSet (S N) :=
    (measurableSet_Icc.prod (measurableSet_spanningSets μ N)).inter
      (measurableSet_le hh_meas.norm.measurable measurable_const)
  let hN (N : ℕ) : ℝ × X → ℂ := (S N).indicator h
  have hhN_meas (N : ℕ) : StronglyMeasurable (hN N) := hh_meas.indicator (hS_meas N)
  let a (N : ℕ) (t : ℝ) : ℝ≥0∞ := eLpNorm (fun x ↦ hN N (t, x)) r μ
  have ha_meas (N : ℕ) : Measurable (a N) := by
    have heq : a N = fun t ↦ eLpNorm (fun x ↦ ‖hN N (t, x)‖ₑ) r μ := by
      funext t
      exact (eLpNorm_eNorm _
        ((hhN_meas N).comp_measurable measurable_prodMk_left).aestronglyMeasurable).symm
    rw [heq]
    exact (hhN_meas N).measurable.eNorm.eLpNorm_prod_right
  let E (N : ℕ) : Set ℝ :=
    Icc (-(N : ℝ)) N ∩ {t | ((N : ℝ) + 1)⁻¹ ≤ (a N t).toReal}
  have hE_meas (N : ℕ) : MeasurableSet (E N) :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (ha_meas N).ennreal_toReal)
  have ha_le (N : ℕ) (t : ℝ) :
      a N t ≤ (N : ℝ≥0∞) * μ (spanningSets μ N) ^ (1 / r.toReal) := by
    have hslice_meas : StronglyMeasurable (fun x ↦ hN N (t, x)) :=
      (hhN_meas N).comp_measurable measurable_prodMk_left
    have hpt : ∀ x, ‖hN N (t, x)‖ₑ ≤ (spanningSets μ N).indicator (fun _ ↦ (N : ℝ≥0∞)) x :=
      fun x ↦ by
        by_cases hx : x ∈ spanningSets μ N
        · rw [Set.indicator_of_mem hx]
          by_cases hmem : (t, x) ∈ S N
          · simp only [hN, Set.indicator_of_mem hmem, ← ofReal_norm, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hmem.2
          · simp [hN, Set.indicator_of_notMem hmem]
        · have hnot : (t, x) ∉ S N := fun hm ↦ hx hm.1.2
          simp [hN, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
    calc a N t ≤ eLpNorm ((spanningSets μ N).indicator (fun _ ↦ (N : ℝ≥0∞))) r μ :=
          eLpNorm_mono_eNorm hslice_meas.aestronglyMeasurable hpt
      _ = (N : ℝ≥0∞) * μ (spanningSets μ N) ^ (1 / r.toReal) := by
          rw [eLpNorm_indicator_const (measurableSet_spanningSets μ N).nullMeasurableSet hr0 hr_top]
          simp
  have ha_ne_top (N : ℕ) (t : ℝ) : a N t ≠ ∞ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_spanningSets_lt_top μ N).ne))
      (ha_le N t)
  have hN_bound (N : ℕ) : eLpNorm ((E N).indicator (a N)) q volume ≤ C := by
    let α (t : ℝ) : ℝ := (a N t).toReal
    let gN (t : ℝ) (x : X) : ℂ :=
      (E N).indicator (fun τ ↦
        ((α τ ^ ((q : ℝ) - r.toReal) : ℝ) : ℂ) •
          (((‖hN N (τ, x)‖ ^ (r.toReal - 2) : ℝ) : ℂ) • hN N (τ, x))) t
    have hgN_joint : StronglyMeasurable (Function.uncurry gN) := by
      have heq : Function.uncurry gN = (E N ×ˢ (univ : Set X)).indicator (fun p : ℝ × X ↦
          ((α p.1 ^ ((q : ℝ) - r.toReal) : ℝ) : ℂ) •
            (((‖hN N p‖ ^ (r.toReal - 2) : ℝ) : ℂ) • hN N p)) := by
        ext ⟨t, x⟩
        by_cases ht : t ∈ E N <;> simp [gN, ht]
      rw [heq]
      refine StronglyMeasurable.indicator ?_ ((hE_meas N).prod MeasurableSet.univ)
      have h1 : StronglyMeasurable (fun p : ℝ × X ↦
          ((α p.1 ^ ((q : ℝ) - r.toReal) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.measurable.comp
          (((ha_meas N).ennreal_toReal.comp measurable_fst).pow_const _)).stronglyMeasurable
      have h2 : StronglyMeasurable (fun p : ℝ × X ↦
          ((‖hN N p‖ ^ (r.toReal - 2) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.measurable.comp
          ((hhN_meas N).norm.measurable.pow_const _)).stronglyMeasurable
      exact h1.smul (h2.smul (hhN_meas N))
    let Kα : ℝ :=
      max (((N : ℝ) + 1)⁻¹ ^ ((q : ℝ) - r.toReal))
        (((N : ℝ) * (μ (spanningSets μ N)).toReal ^ (1 / r.toReal)) ^ ((q : ℝ) - r.toReal))
    have hα_pos (t : ℝ) (ht : t ∈ E N) : 0 < α t :=
      lt_of_lt_of_le (inv_pos.2 (by positivity)) ht.2
    have hα_upper (t : ℝ) : α t ≤ (N : ℝ) * (μ (spanningSets μ N)).toReal ^ (1 / r.toReal) := by
      have hfin : (N : ℝ≥0∞) * μ (spanningSets μ N) ^ (1 / r.toReal) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_spanningSets_lt_top μ N).ne)
      have hle := ENNReal.toReal_mono hfin (ha_le N t)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow] at hle
    have hα_pow_le (t : ℝ) (ht : t ∈ E N) : α t ^ ((q : ℝ) - r.toReal) ≤ Kα := by
      by_cases hqr : 0 ≤ (q : ℝ) - r.toReal
      · exact (Real.rpow_le_rpow (hα_pos t ht).le (hα_upper t) hqr).trans (le_max_right _ _)
      · push Not at hqr
        exact (Real.rpow_le_rpow_of_nonpos (inv_pos.2 (by positivity)) ht.2 hqr.le).trans
          (le_max_left _ _)
    have hKα_nonneg : 0 ≤ Kα := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
    have hgN_norm (t : ℝ) (x : X) :
        ‖gN t x‖ ≤ (E N).indicator (fun τ ↦ α τ ^ ((q : ℝ) - r.toReal)) t *
          ‖hN N (t, x)‖ ^ (r.toReal - 1) := by
      by_cases ht : t ∈ E N
      · calc ‖gN t x‖ = ‖((α t ^ ((q : ℝ) - r.toReal) : ℝ) : ℂ)‖ *
              ‖((‖hN N (t, x)‖ ^ (r.toReal - 2) : ℝ) : ℂ) • hN N (t, x)‖ := by
                simp only [gN, Set.indicator_of_mem ht, norm_smul]
          _ = α t ^ ((q : ℝ) - r.toReal) *
              ‖((‖hN N (t, x)‖ ^ (r.toReal - 2) : ℝ) : ℂ) • hN N (t, x)‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hα_pos t ht).le _)]
          _ ≤ (E N).indicator (fun τ ↦ α τ ^ ((q : ℝ) - r.toReal)) t *
              ‖hN N (t, x)‖ ^ (r.toReal - 1) := by
                rw [Set.indicator_of_mem ht]
                exact mul_le_mul_of_nonneg_left
                  (norm_ofReal_rpow_sub_two_smul_le (𝕜 := ℂ) r.toReal (hN N (t, x)))
                  (Real.rpow_nonneg (hα_pos t ht).le _)
      · simp [gN, Set.indicator_of_notMem ht]
    have hgN_pt_le (t : ℝ) (x : X) : ‖gN t x‖ ≤ Kα * (N : ℝ) ^ (r.toReal - 1) := by
      calc ‖gN t x‖ ≤ (E N).indicator (fun τ ↦ α τ ^ ((q : ℝ) - r.toReal)) t *
              ‖hN N (t, x)‖ ^ (r.toReal - 1) := hgN_norm t x
        _ ≤ Kα * (N : ℝ) ^ (r.toReal - 1) := by
            refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (norm_nonneg _) _) hKα_nonneg
            · by_cases ht : t ∈ E N
              · rw [Set.indicator_of_mem ht]; exact hα_pow_le t ht
              · rw [Set.indicator_of_notMem ht]; exact hKα_nonneg
            · refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
              by_cases hmem : (t, x) ∈ S N
              · simp only [hN, Set.indicator_of_mem hmem]; exact hmem.2
              · simp only [hN, Set.indicator_of_notMem hmem, norm_zero]; positivity
    have hgN_supp_x (t : ℝ) (x : X) (hx : x ∉ spanningSets μ N) : gN t x = 0 := by
      have hnot : (t, x) ∉ S N := fun hm ↦ hx hm.1.2
      have hh0 : hN N (t, x) = 0 := Set.indicator_of_notMem hnot h
      by_cases ht : t ∈ E N <;> simp [gN, ht, hh0]
    have hgN_mem2 (t : ℝ) : MemLp (gN t) 2 μ := by
      have hmeas_t : AEStronglyMeasurable (gN t) μ :=
        (hgN_joint.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      have htop : MemLp (gN t) ∞ μ :=
        memLp_top_of_bound hmeas_t (Kα * (N : ℝ) ^ (r.toReal - 1)) (ae_of_all _ (hgN_pt_le t))
      exact htop.mono_exponent_of_measure_support_ne_top (hgN_supp_x t)
        (measure_spanningSets_lt_top μ N).ne le_top
    let G (t : ℝ) : Lp ℂ 2 μ := (hgN_mem2 t).toLp (gN t)
    have hG_supp (t : ℝ) (ht : t ∉ Icc (-(N : ℝ)) N) : G t = 0 := by
      have htE : t ∉ E N := fun hm ↦ ht hm.1
      have hg0 : gN t = 0 := by
        funext x
        simp [gN, Set.indicator_of_notMem htE]
      apply Lp.ext
      filter_upwards [(hgN_mem2 t).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
      rw [h1, h2, hg0]
    have hG_norm (t : ℝ) :
        ‖G t‖ ≤ Kα * (N : ℝ) ^ (r.toReal - 1) * (μ (spanningSets μ N)).toReal ^ (2⁻¹ : ℝ) := by
      rw [Lp.norm_toLp]
      have hle : eLpNorm (gN t) 2 μ ≤
          ENNReal.ofReal (Kα * (N : ℝ) ^ (r.toReal - 1)) *
            μ (spanningSets μ N) ^ (1 / (2 : ℝ≥0∞).toReal) := by
        have hmeas_t : AEStronglyMeasurable (gN t) μ :=
          (hgN_joint.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        have hpt : ∀ x, ‖gN t x‖ₑ ≤ (spanningSets μ N).indicator
            (fun _ ↦ ENNReal.ofReal (Kα * (N : ℝ) ^ (r.toReal - 1))) x := fun x ↦ by
          by_cases hx : x ∈ spanningSets μ N
          · rw [Set.indicator_of_mem hx, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hgN_pt_le t x)
          · rw [hgN_supp_x t x hx, eNorm_zero, Set.indicator_of_notMem hx]
        calc eLpNorm (gN t) 2 μ
            ≤ eLpNorm ((spanningSets μ N).indicator
                (fun _ ↦ ENNReal.ofReal (Kα * (N : ℝ) ^ (r.toReal - 1)))) 2 μ :=
              eLpNorm_mono_eNorm hmeas_t hpt
          _ = ENNReal.ofReal (Kα * (N : ℝ) ^ (r.toReal - 1)) *
                μ (spanningSets μ N) ^ (1 / (2 : ℝ≥0∞).toReal) := by
              rw [eLpNorm_indicator_const (measurableSet_spanningSets μ N).nullMeasurableSet
                two_ne_zero ENNReal.ofNat_ne_top]
              simp
      have hfin : ENNReal.ofReal (Kα * (N : ℝ) ^ (r.toReal - 1)) *
            μ (spanningSets μ N) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_spanningSets_lt_top μ N).ne)
      have hreal := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofNat, one_div] at hreal
      exact hreal
    have hG_meas : AEStronglyMeasurable G volume := by
      refine aestronglyMeasurable_slice_toLp (T := (N : ℝ)) (K := spanningSets μ N)
        (measurableSet_spanningSets μ N) (measure_spanningSets_lt_top μ N).ne hgN_joint
        (fun p ↦ hgN_pt_le p.1 p.2) (fun p hp ↦ ?_) hgN_mem2
      rcases p with ⟨t, x⟩
      change gN t x = 0
      by_cases ht : t ∈ Icc (-(N : ℝ)) N
      · exact hgN_supp_x t x (fun hx ↦ hp ⟨ht, hx⟩)
      · have htE : t ∉ E N := fun hm ↦ ht hm.1
        simp [gN, htE]
    set XN := eLpNorm ((E N).indicator (a N)) q volume with hXN_def
    have hXN_ne_top : XN ≠ ∞ := by
      have hbd : XN ≤ (N : ℝ≥0∞) * μ (spanningSets μ N) ^ (1 / r.toReal) *
          volume (Icc (-(N : ℝ)) N) ^ (1 / (q : ℝ)) := by
        have hpt : ∀ t, ‖(E N).indicator (a N) t‖ₑ ≤
            (Icc (-(N : ℝ)) N).indicator
              (fun _ ↦ (N : ℝ≥0∞) * μ (spanningSets μ N) ^ (1 / r.toReal)) t := fun t ↦ by
          simp only [eNorm_eq_self]
          by_cases ht : t ∈ Icc (-(N : ℝ)) N
          · rw [Set.indicator_of_mem ht]
            by_cases htE : t ∈ E N
            · rw [Set.indicator_of_mem htE]; exact ha_le N t
            · rw [Set.indicator_of_notMem htE]; exact zero_le
          · have htE : t ∉ E N := fun hm ↦ ht hm.1
            rw [Set.indicator_of_notMem htE, Set.indicator_of_notMem ht]
        calc XN ≤ eLpNorm ((Icc (-(N : ℝ)) N).indicator
              (fun _ ↦ (N : ℝ≥0∞) * μ (spanningSets μ N) ^ (1 / r.toReal))) q volume :=
              eLpNorm_mono_eNorm ((ha_meas N).indicator (hE_meas N)).aestronglyMeasurable hpt
          _ = (N : ℝ≥0∞) * μ (spanningSets μ N) ^ (1 / r.toReal) *
                volume (Icc (-(N : ℝ)) N) ^ (1 / (q : ℝ)) := by
              rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet hq0
                ENNReal.coe_ne_top]
              simp
      refine ne_top_of_le_ne_top ?_ hbd
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_spanningSets_lt_top μ N).ne)) ?_
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hinner_slice : ∀ᵐ t ∂(volume : Measure ℝ),
        ⟪u t, G t⟫_ℂ = (((E N).indicator (fun τ ↦ α τ ^ (q : ℝ)) t : ℝ) : ℂ) := by
      filter_upwards [hh_ae] with t ht
      rw [L2.inner_def]
      have hpt : (fun x ↦ ⟪(u t : X → ℂ) x, (G t : X → ℂ) x⟫_ℂ) =ᵐ[μ]
          fun x ↦ (E N).indicator (fun τ ↦
            ((α τ ^ ((q : ℝ) - r.toReal) : ℝ) : ℂ) * ((‖hN N (τ, x)‖ ^ r.toReal : ℝ) : ℂ)) t := by
        filter_upwards [ht, (hgN_mem2 t).coeFn_toLp] with x htx hgx
        rw [← htx, hgx]
        by_cases htE : t ∈ E N
        · rw [Set.indicator_of_mem htE]
          dsimp only [gN]
          rw [Set.indicator_of_mem htE, inner_smul_right]
          have hpair_x : ⟪h (t, x), ((‖hN N (t, x)‖ ^ (r.toReal - 2) : ℝ) : ℂ) • hN N (t, x)⟫_ℂ =
              ((‖hN N (t, x)‖ ^ r.toReal : ℝ) : ℂ) := by
            by_cases hmem : (t, x) ∈ S N
            · have hheq : hN N (t, x) = h (t, x) := Set.indicator_of_mem hmem h
              rw [hheq]
              exact inner_ofReal_rpow_sub_two_smul (𝕜 := ℂ) hr_pos.ne' (h (t, x))
            · have hh0 : hN N (t, x) = 0 := Set.indicator_of_notMem hmem h
              simp [hh0, Real.zero_rpow hr_pos.ne']
          rw [hpair_x]
        · simp [gN, htE]
      rw [integral_congr_ae hpt]
      by_cases htE : t ∈ E N
      · simp only [Set.indicator_of_mem htE]
        rw [integral_const_mul]
        have hmem_hN : MemLp (fun x ↦ hN N (t, x)) r μ :=
          memLp_iff.2 (ha_ne_top N t).lt_top
        have hint_r :
            ∫ x, ((‖hN N (t, x)‖ ^ r.toReal : ℝ) : ℂ) ∂μ = ((α t ^ r.toReal : ℝ) : ℂ) := by
          rw [integral_complex_ofReal]
          congr 1
          have hnonneg : 0 ≤ ∫ x, ‖hN N (t, x)‖ ^ r.toReal ∂μ :=
            integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
          have hnorm := hmem_hN.eLpNorm_eq_integral_rpow_norm hr0 hr_top
          have hreal := congrArg ENNReal.toReal hnorm
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)] at hreal
          change α t = (∫ x, ‖hN N (t, x)‖ ^ r.toReal ∂μ) ^ r.toReal⁻¹ at hreal
          rw [hreal, Real.rpow_inv_rpow hnonneg hr_pos.ne']
        rw [hint_r, ← Complex.ofReal_mul, ← Real.rpow_add (hα_pos t htE), sub_add_cancel]
      · simp [htE]
    have hXN_rpow : XN ^ (q : ℝ) = ‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ := by
      have hmeas_ind : AEStronglyMeasurable ((E N).indicator (fun τ ↦ α τ)) volume :=
        ((ha_meas N).ennreal_toReal.indicator (hE_meas N)).aestronglyMeasurable
      have hcongr_XN : eLpNorm ((E N).indicator (fun τ ↦ α τ)) q volume = XN := by
        rw [hXN_def, ← eLpNorm_eNorm _ hmeas_ind]
        refine eLpNorm_congr_ae (ae_of_all _ fun t ↦ ?_)
        change ‖(E N).indicator (fun τ ↦ α τ) t‖ₑ = (E N).indicator (a N) t
        by_cases htE : t ∈ E N
        · rw [Set.indicator_of_mem htE, Set.indicator_of_mem htE,
            Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top N t)]
        · simp [htE]
      have hmem_ind : MemLp ((E N).indicator (fun τ ↦ α τ)) q volume :=
        memLp_iff.2 (hcongr_XN ▸ hXN_ne_top.lt_top)
      have hq_eq := hmem_ind.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℂ) hq0 ENNReal.coe_ne_top
      rw [hcongr_XN, ENNReal.coe_toReal] at hq_eq
      rw [hq_eq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hinner_slice] with t ht
      rw [ht]
      congr 1
      change ‖(E N).indicator (fun τ ↦ α τ) t‖ ^ (q : ℝ) = (E N).indicator (fun τ ↦ α τ ^ (q : ℝ)) t
      by_cases htE : t ∈ E N
      · rw [Set.indicator_of_mem htE, Set.indicator_of_mem htE,
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
      · rw [Set.indicator_of_notMem htE, Set.indicator_of_notMem htE, norm_zero,
          Real.zero_rpow hq_pos.ne']
    have hG_dual_slice (t : ℝ) :
        eLpNorm (G t) r' μ ≤ (E N).indicator (fun τ ↦ a N τ ^ ((q : ℝ) - 1)) t := by
      rw [eLpNorm_congr_ae (hgN_mem2 t).coeFn_toLp]
      by_cases htE : t ∈ E N
      · rw [Set.indicator_of_mem htE]
        let gN₀ (x : X) : ℂ := ((‖hN N (t, x)‖ ^ (r.toReal - 2) : ℝ) : ℂ) • hN N (t, x)
        have hgN₀_meas : AEStronglyMeasurable gN₀ μ :=
          ((Complex.continuous_ofReal.measurable.comp
            (((hhN_meas N).comp_measurable measurable_prodMk_left).norm.measurable.pow_const
              _)).stronglyMeasurable.smul
            ((hhN_meas N).comp_measurable measurable_prodMk_left)).aestronglyMeasurable
        have hgN_eq : gN t = ((α t ^ ((q : ℝ) - r.toReal) : ℝ) : ℂ) • gN₀ := by
          funext x
          simp [gN, gN₀, htE]
        have hgN₀_le : ∀ᵐ x ∂μ, ‖gN₀ x‖ ≤ ‖hN N (t, x)‖ ^ (r.toReal - 1) :=
          ae_of_all _ fun x ↦ norm_ofReal_rpow_sub_two_smul_le (𝕜 := ℂ) r.toReal (hN N (t, x))
        have hstep1 : eLpNorm gN₀ r' μ ≤ a N t ^ (r.toReal - 1) :=
          eLpNorm_le_eLpNorm_rpow_toReal_sub_one (q := r) (q' := r') hr_top hgN₀_meas hgN₀_le
        rw [hgN_eq, eLpNorm_const_smul]
        have hscale : ‖((α t ^ ((q : ℝ) - r.toReal) : ℝ) : ℂ)‖ₑ = a N t ^ ((q : ℝ) - r.toReal) := by
          rw [← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (hα_pos t htE).le _),
            ← ENNReal.ofReal_rpow_of_pos (hα_pos t htE),
            ENNReal.ofReal_toReal (ha_ne_top N t)]
        rw [hscale]
        have ha_pos : a N t ≠ 0 := by
          intro h0
          have := hα_pos t htE
          simp [α, h0] at this
        calc a N t ^ ((q : ℝ) - r.toReal) * eLpNorm gN₀ r' μ
            ≤ a N t ^ ((q : ℝ) - r.toReal) * a N t ^ (r.toReal - 1) := by gcongr
          _ = a N t ^ ((q : ℝ) - 1) := by
              rw [← ENNReal.rpow_add _ _ ha_pos (ha_ne_top N t)]
              congr 1
              ring
      · have hg0 : gN t = 0 := by
          funext x
          simp [gN, Set.indicator_of_notMem htE]
        rw [hg0, eLpNorm_zero]
        exact zero_le
    have hG_dual : eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p volume ≤ XN ^ ((q : ℝ) - 1) := by
      have hmeas_G : AEStronglyMeasurable (fun t ↦ eLpNorm (G t) r' μ) volume :=
        (hG_meas.aemeasurable_eLpNorm_Lp .rfl r').aestronglyMeasurable
      have hmeas_rhs : AEStronglyMeasurable
          (fun t ↦ (E N).indicator (fun τ ↦ a N τ ^ ((q : ℝ) - 1)) t) volume :=
        (((ha_meas N).pow_const _).indicator (hE_meas N)).aestronglyMeasurable
      have hmono : eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p volume ≤
          eLpNorm (fun t ↦ (E N).indicator (fun τ ↦ a N τ ^ ((q : ℝ) - 1)) t) p volume :=
        eLpNorm_mono_eNorm hmeas_G fun t ↦ by simpa only [eNorm_eq_self] using hG_dual_slice t
      refine hmono.trans ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.coe_ne_top hmeas_rhs,
        ENNReal.coe_toReal, hXN_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.coe_ne_top
          ((ha_meas N).indicator (hE_meas N)).aestronglyMeasurable,
        ENNReal.coe_toReal]
      simp only [eNorm_eq_self]
      have hpq_exp : ((q : ℝ) - 1) * (p : ℝ) = (q : ℝ) := hpq.coe.symm.sub_one_mul_conj
      have hpq_inv : (1 : ℝ) / (p : ℝ) = 1 / (q : ℝ) * ((q : ℝ) - 1) := by
        have := hpq.coe.inv_add_inv_eq_one
        field_simp at this ⊢
        linarith
      have hint_eq : ∫⁻ t, (E N).indicator (fun τ ↦ a N τ ^ ((q : ℝ) - 1)) t ^ (p : ℝ) =
          ∫⁻ t, (E N).indicator (a N) t ^ (q : ℝ) := by
        refine lintegral_congr fun t ↦ ?_
        by_cases htE : t ∈ E N
        · rw [Set.indicator_of_mem htE, Set.indicator_of_mem htE, ← ENNReal.rpow_mul, hpq_exp]
        · rw [Set.indicator_of_notMem htE, Set.indicator_of_notMem htE,
            ENNReal.zero_rpow_of_pos (by exact_mod_cast hpq.pos),
            ENNReal.zero_rpow_of_pos hq_pos]
      rw [hint_eq, ← ENNReal.rpow_mul, hpq_inv]
    refine ENNReal.le_of_rpow_le_mul_rpow_sub_one (r := (q : ℝ)) hXN_ne_top ?_
    calc XN ^ (q : ℝ) = ‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ := hXN_rpow
      _ ≤ C * eLpNorm (fun t ↦ eLpNorm (G t) r' μ) p volume :=
          hC G (Kα * (N : ℝ) ^ (r.toReal - 1) * (μ (spanningSets μ N)).toReal ^ (2⁻¹ : ℝ))
            (N : ℝ) hG_meas hG_norm hG_supp
      _ ≤ C * XN ^ ((q : ℝ) - 1) := by gcongr
  have ha_tendsto : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun N : ℕ ↦ (E N).indicator (a N) t) atTop (𝓝 (eLpNorm (u t) r μ)) := by
    filter_upwards [hh_ae] with t ht
    have hslice_tendsto :
        Tendsto (fun N : ℕ ↦ a N t) atTop (𝓝 (eLpNorm (fun x ↦ h (t, x)) r μ)) := by
      have hmono_x : ∀ x, Monotone fun N : ℕ ↦ ‖hN N (t, x)‖ₑ := fun x N₁ N₂ hle ↦ by
        by_cases h1 : (t, x) ∈ S N₁
        · have hnorm1 : ‖h (t, x)‖ ≤ N₁ := h1.2
          have h2 : (t, x) ∈ S N₂ :=
            ⟨⟨Icc_subset_Icc (by gcongr) (by gcongr) h1.1.1,
              monotone_spanningSets μ hle h1.1.2⟩, hnorm1.trans (Nat.cast_le.2 hle)⟩
          simp [hN, h1, h2]
        · simp [hN, h1]
      have hsup_x : ∀ x, ⨆ N : ℕ, ‖hN N (t, x)‖ₑ = ‖h (t, x)‖ₑ := fun x ↦ by
        refine le_antisymm (iSup_le fun N ↦ ?_) ?_
        · by_cases hm : (t, x) ∈ S N <;> simp [hN, hm]
        · obtain ⟨N₁, hN₁⟩ := exists_nat_ge |t|
          obtain ⟨N₂, hN₂⟩ := (eventually_mem_spanningSets μ x).exists
          obtain ⟨N₃, hN₃⟩ := exists_nat_ge ‖h (t, x)‖
          set N := max (max N₁ N₂) N₃
          have hm : (t, x) ∈ S N := by
            refine ⟨⟨?_, monotone_spanningSets μ
                (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN₂⟩,
              hN₃.trans (Nat.cast_le.2 (le_max_right _ _))⟩
            rw [Set.mem_Icc]
            exact abs_le.1 (hN₁.trans (Nat.cast_le.2
              (le_trans (le_max_left N₁ N₂) (le_max_left _ _))))
          have heq : ‖hN N (t, x)‖ₑ = ‖h (t, x)‖ₑ := by simp [hN, hm]
          exact heq ▸ le_iSup (fun n ↦ ‖hN n (t, x)‖ₑ) N
      have hsup_a : ⨆ N : ℕ, a N t = eLpNorm (fun x ↦ h (t, x)) r μ := by
        have hrew : ∀ N, a N t = eLpNorm (fun x ↦ ‖hN N (t, x)‖ₑ) r μ := fun N ↦
          (eLpNorm_eNorm _
            ((hhN_meas N).comp_measurable measurable_prodMk_left).aestronglyMeasurable).symm
        simp_rw [hrew]
        have hiSup := eLpNorm_iSup_eq_iSup_eLpNorm (μ := μ) (p := r)
          (f := fun N x ↦ ‖hN N (t, x)‖ₑ)
          (fun N ↦
            ((hhN_meas N).comp_measurable measurable_prodMk_left).measurable.eNorm.aemeasurable)
          (ae_of_all μ hmono_x)
        rw [← hiSup]
        simp_rw [hsup_x]
        exact eLpNorm_eNorm _ (hh_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      have ha_mono : Monotone fun N ↦ a N t := fun N₁ N₂ hle ↦
        eLpNorm_mono_eNorm
          ((hhN_meas N₁).comp_measurable measurable_prodMk_left).aestronglyMeasurable
          fun x ↦ hmono_x x hle
      rw [← hsup_a]
      exact tendsto_atTop_iSup ha_mono
    rw [← eLpNorm_congr_ae ht]
    rcases eq_or_ne (eLpNorm (fun x ↦ h (t, x)) r μ) 0 with h0 | hpos
    · rw [h0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 ▸ hslice_tendsto)
        (fun _ ↦ zero_le) fun N ↦ ?_
      by_cases htE : t ∈ E N <;> simp [htE]
    · have hev_Icc : ∀ᶠ N : ℕ in atTop, t ∈ Icc (-(N : ℝ)) N := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge |t|
        filter_upwards [eventually_ge_atTop N₀] with N hN
        rw [Set.mem_Icc]
        exact abs_le.1 (hN₀.trans (Nat.cast_le.2 hN))
      have hpos' : 0 < eLpNorm (fun x ↦ h (t, x)) r μ := pos_iff_ne_zero.2 hpos
      obtain ⟨c, hc0, hc_lt⟩ := exists_between hpos'
      have hc_ne_top : c ≠ ∞ := ne_top_of_lt hc_lt
      have hev_a : ∀ᶠ N : ℕ in atTop, c < a N t :=
        hslice_tendsto.eventually (Ioi_mem_nhds hc_lt)
      have hev_inv : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1)⁻¹ ≤ c.toReal := by
        have hc_real : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hc_ne_top
        have htend_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact (htend_inv.eventually (Iio_mem_nhds hc_real)).mono fun _ h ↦ h.le
      refine hslice_tendsto.congr' ?_
      filter_upwards [hev_Icc, hev_a, hev_inv] with N hN1 hN2 hN3
      have hN_ge : ((N : ℝ) + 1)⁻¹ ≤ (a N t).toReal :=
        hN3.trans (ENNReal.toReal_mono (ha_ne_top N t) hN2.le)
      have htE : t ∈ E N := ⟨hN1, hN_ge⟩
      exact (Set.indicator_of_mem htE (a N)).symm
  exact eLpNorm_ennreal_le_of_ae_tendsto (fun N ↦ ((ha_meas N).indicator (hE_meas N)).aemeasurable)
    ha_tendsto (Frequently.of_forall hN_bound)

/-! ### Direct mixed-norm homogeneous and full-time two-pair Strichartz estimates -/

/-- **Direct mixed-norm homogeneous Strichartz estimate.** Let `U : ℝ → L²(X, μ) →L[ℂ] L²(X, μ)`
have dispersive decay of rate `σ` on a σ-finite measure space `(X, μ)`, and let `(q, r)` be a
non-endpoint `σ`-admissible pair with `2 < q < ∞` and `r < ∞`. If `t ↦ (U t)† (G t)` is almost
everywhere strongly measurable whenever `G` is, then there exists `C : ℝ≥0` such that for every
`f ∈ L²(X, μ)` with `t ↦ U t f` almost everywhere strongly measurable,
`‖t ↦ ‖U t f‖_{L^r(μ)}‖_{L^q(ℝ)} ≤ C ‖f‖₂`. -/
theorem HasDispersiveDecay.exists_eLpNorm_mixed_apply_le [SigmaFinite μ]
    {σ : ℝ} {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q : ℝ≥0} {r r' : ℝ≥0∞} (hq : 2 < q) [r'.HolderConjugate r] (hr_top : r ≠ ∞)
    (hadm : IsStrichartzAdmissible σ (q : ℝ≥0∞) r) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume →
      eLpNorm (fun t ↦ eLpNorm (U t f) r μ) q volume ≤ C * ‖f‖ₑ := by
  have hq1 : 1 < q := one_lt_two.trans hq
  set p : ℝ≥0 := q.conjExponent
  have hpq : p.HolderConjugate q := (NNReal.HolderConjugate.conjExponent hq1).symm
  obtain ⟨C, hC⟩ := hU.exists_enorm_integral_inner_apply_le (p := p) (q := q) (r := r) (r' := r')
    hq hpq hadm
  refine ⟨C, fun f hf ↦ ?_⟩
  have hr_one : 1 < r := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hadm.two_le_space
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖U t f‖ ≤ (M₁ : ℝ) * ‖f‖ :=
    ae_of_all _ fun t ↦ ((U t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hU.norm_le t) (norm_nonneg f))
  refine eLpNorm_mixed_le_of_forall_enorm_integral_inner_le (p := p) (q := q) (r := r) (r' := r')
    hq1 hpq hr_one hr_top hf hbound fun G M T hG hGM hGsupp ↦ ?_
  have hint : Integrable (fun t ↦ ((U t)†) (G t)) volume := by
    have hmeas := hU_adj_meas G hG
    have hdom : Integrable ((Icc (-T) T).indicator (fun _ ↦ (M₁ : ℝ) * max M 0)) volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (eNorm_ne_top))
    refine hdom.mono' hmeas (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Icc (-T) T
    · rw [Set.indicator_of_mem ht]
      calc ‖((U t)†) (G t)‖ ≤ ‖(U t)†‖ * ‖G t‖ := ((U t)†).le_opNorm (G t)
        _ = ‖U t‖ * ‖G t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (M₁ : ℝ) * max M 0 :=
            mul_le_mul (hU.norm_le t) ((hGM t).trans (le_max_left M 0)) (norm_nonneg _)
              M₁.coe_nonneg
    · rw [Set.indicator_of_notMem ht, hGsupp t ht, map_zero, norm_zero]
  exact hC f G hG hint

/-- **Full-time two-pair `T_{q₁, r₁} T_{q₂, r₂}^*` Strichartz estimate.** Under dispersive decay
of rate `σ` and any two non-endpoint `σ`-admissible pairs `(q₁, r₁)` (`2 < q₁ < ∞`, `r₁ < ∞`) and
`(q₂, r₂)` (`2 < q₂ < ∞`, with Hölder conjugate `p₂` of `q₂` and `r₂'` of `r₂`),
`‖t ↦ ‖U t (∫ s, (U s)† (F s))‖_{L^{r₁}}‖_{L^{q₁}} ≤ C ‖F‖_{L^{p₂} L^{r₂'}}`. -/
theorem HasDispersiveDecay.exists_eLpNorm_mixed_apply_integral_adjoint_le [SigmaFinite μ]
    {σ : ℝ} {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_meas : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q₁ : ℝ≥0} {r₁ r₁' : ℝ≥0∞} (hq₁ : 2 < q₁) [r₁'.HolderConjugate r₁] (hr₁_top : r₁ ≠ ∞)
    (hadm₁ : IsStrichartzAdmissible σ (q₁ : ℝ≥0∞) r₁)
    {p₂ q₂ : ℝ≥0} {r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) (hpq₂ : p₂.HolderConjugate q₂)
    [r₂'.HolderConjugate r₂] (hadm₂ : IsStrichartzAdmissible σ (q₂ : ℝ≥0∞) r₂) :
    ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F volume →
      Integrable (fun s ↦ ((U s)†) (F s)) volume →
      eLpNorm (fun t ↦ eLpNorm (U t (∫ s, ((U s)†) (F s))) r₁ μ) q₁ volume ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ volume := by
  obtain ⟨C₁, hC₁⟩ := hU.exists_eLpNorm_mixed_apply_le hU_adj_meas (r' := r₁') hq₁ hr₁_top hadm₁
  obtain ⟨C₂, hC₂⟩ := hU.exists_enorm_integral_adjoint_le (r' := r₂') hq₂ hpq₂ hadm₂
  refine ⟨C₁ * C₂, fun F hF hUF ↦ ?_⟩
  calc eLpNorm (fun t ↦ eLpNorm (U t (∫ s, ((U s)†) (F s))) r₁ μ) q₁ volume
      ≤ C₁ * ‖∫ s, ((U s)†) (F s)‖ₑ := hC₁ _ (hU_meas _)
    _ ≤ C₁ * (C₂ * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ volume) := by
        gcongr
        exact hC₂ F hF hUF
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ volume := by
        rw [ENNReal.coe_mul, mul_assoc]

end MixedNormDuality

end TauCeti
